"""Run with the CGES executable as argument. Check every proposal at a shared destination."""
from collections import defaultdict
from itertools import product
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile


def destination(move):
    return "h1" if move == "aaa" else "h2" if move[0] == "a" else "h3"


agents = "ABC"
moves = ["".join(m) for m in product("ab", repeat=3)]
states = {
    s: {"labels": [s], "transitions": [
        {"actions": dict(zip(agents, m)), "to": destination(m) if s == "h0" else s}
        for m in moves
    ]} for s in ("h0", "h1", "h2", "h3")
}
game = {
    "name": "shared-destinations", "type": "explicit", "ap": list(states),
    "agents": {a: {"actions": ["a", "b"], "goal": "F h1", "payoff": False} for a in agents},
    "arena": {"initial": "h0", "states": states},
}
with tempfile.TemporaryDirectory() as tmp:
    model, graph = Path(tmp) / "game.json", Path(tmp) / "sg.dot"
    model.write_text(json.dumps(game))
    subprocess.run([sys.argv[1], "--game", model, "--write-dot-sg", graph], check=True)
    dot = graph.read_text()

nodes = {i: (s, frozenset(names.split(","))) for i, s, names in
         re.findall(r'^(ES_\d+) \[.*?label="\{(h\d)\|([^|]*)\|', dot, re.M)}
start, = [i for i, (s, _) in nodes.items() if s == "h0"]
actual = defaultdict(set)
for target, label in re.findall(rf'^{start} -> (ES_\d+) \[label="([^"]+)",style=dotted', dot, re.M):
    actions = label.split(", ")
    assert len(actions) % len(agents) == 0
    for j in range(0, len(actions), len(agents)):
        actual["".join(actions[j:j+len(agents)])].add(nodes[target])

for m in moves:
    expected = defaultdict(set)
    for j, agent in enumerate(agents):
        alternative = m[:j] + ("b" if m[j] == "a" else "a") + m[j+1:]
        if destination(alternative) != destination(m):
            expected[destination(alternative)].add(agent)
    assert actual[m] == {(s, frozenset(ids)) for s, ids in expected.items()}, (m, actual[m], expected)
print("Verified all eight proposals")
