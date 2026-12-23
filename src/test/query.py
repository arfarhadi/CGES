"""Run from the repository root with the installed CGES executable as argument."""
from pathlib import Path
import json
import re
import subprocess
import sys
import tempfile


def ask(session, text):
    session.stdin.write(text + "\n")
    session.stdin.flush()


def read_until(session, marker):
    output = ""
    while not output.endswith(marker):
        ch = session.stderr.read(1)
        assert ch, output
        output += ch
    return output


for solver in ("GRAPH_SEARCH", "BMC"):
    with tempfile.TemporaryDirectory() as directory:
        args = [sys.argv[1], "--game", "data/test/query.json", "--query", directory, "--rg-solver", solver]
        with subprocess.Popen(args, stdin=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as session:
            prompt = "next or quit > "
            initial = read_until(session, prompt)
            original = next(Path(directory).glob("*/solution-1-0.dot"))
            dot = original.read_text()
            punishment = re.search(r"HS_0 -> (GS_\d+)", dot).group(1)
            for i, state in enumerate(["HS_0", punishment, "HS_0"], 1):
                ask(session, state)
                options = read_until(session, "cancel > ")
                main = re.search(r"Main move: (\w+)", options).group(1)
                moves = re.findall(r"^\d+\) (\w+)", options, re.M)
                assert main not in moves and moves
                if i == 1:
                    first = options
                if i == 3:
                    assert options == first
                ask(session, "1")
                response = read_until(session, prompt)
                assert "Port automaton:" in response, response
                result = original.with_name(f"solution-1-{i}.dot").read_text()
                if state == "HS_0":
                    assert re.search(r'HS_0 -> HS_\d+ \[label="' + moves[0] + '",penwidth=2', result)
                else:
                    # Follow the same deviation, even if DOT numbering changed.
                    target = re.search(r"HS_0 -> (GS_\d+)", result)
                    if target and re.search(r'HS_0 -> HS_\d+ \[label="' + re.search(
                            r'HS_0 -> HS_\d+ \[label="(\w+)"', dot).group(1) + '"', result):
                        assert re.search(target.group(1) + r' -> GS_\d+ \[label="' + moves[0] + '",penwidth=2', result)
                assert original.read_text() == dot
            ask(session, "quit")
            assert session.wait(timeout=10) == 0
            print(solver, "passed")

        # A winning agent can choose the dead end safely, but then F p fails.
        game = json.loads(Path("data/test/query.json").read_text())
        game["agents"]["A"].update(goal="F p", payoff=True)
        states = game["arena"]["states"]
        states["dead"] = {"labels": [], "transitions": [{"actions": {"A": "*"}, "to": "dead"}]}
        for edge in states["start"]["transitions"][:2]:
            edge["to"] = "dead"
        model = Path(directory) / "dead.json"
        model.write_text(json.dumps(game))
        args[2] = str(model)
        run = subprocess.run(args, input="HS_0\n1\nquit\n", text=True, capture_output=True, timeout=30, check=True)
        assert "No equilibrium for this payoff" in run.stderr, run.stderr
        print(solver, "dead end passed")
