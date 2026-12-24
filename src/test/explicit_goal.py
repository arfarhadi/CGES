"""Run from the repository root with the installed CGES executable as argument."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

# Both variants have the same arena and agent goals. The FG property is
# impossible because the only successor of s0 is s1. GF s0 is unavoidable.
with tempfile.TemporaryDirectory() as directory:
    path = Path(directory) / "game.json"
    base = Path("data/models/gifford/gifford2-fg.json")
    model = json.loads(base.read_text())
    for goal, exists in [(model["goal"], False), ("G F s0", True), (None, True)]:
        if goal is None:
            del model["goal"]
        else:
            model["goal"] = goal
        path.write_text(json.dumps(model))
        result = subprocess.run(
            [sys.argv[1], "--game", path, "--rg-solver", "GRAPH_SEARCH"],
            check=True, capture_output=True, text=True,
        )
        assert bool(result.stdout.strip()) == exists, (goal, result)
