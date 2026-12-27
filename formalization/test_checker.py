"""CLI integration tests. Pass an Oink executable to regenerate solutions."""
from pathlib import Path
import tempfile, random, subprocess, sys
root = Path(__file__).resolve().parent
exe = root / ".lake/build/bin/oinkcheck"
game = root / "examples/mixed.pg"
sol = root / "examples/mixed.sol"
def check(name, g, s, expected):
    proc = subprocess.run([exe,g,s], capture_output=True, text=True, timeout=15)
    msg = (proc.stdout+proc.stderr).strip()
    if proc.returncode != expected:
        raise RuntimeError(f"{name}: {msg} {g.read_text()} {s.read_text()}")
    print(name, msg)
check("mixed",game,sol,0)
with tempfile.TemporaryDirectory() as tmp:
    g,s = Path(tmp)/"test.pg",Path(tmp)/"test.sol"
    for name,before,after in [
        ("even-losing-loop","0 0 1;","0 0 0;"),
        ("odd-losing-loop","2 1 3;","2 1 2;"),
        ("wrong-region","4 0 0;","4 1;"),
        ("cross-region","5 1 2;","5 1 0;"),
        ("illegal","0 0 1;","0 0 5;"),
        ("missing-move","0 0 1;","0 0;"),
        ("duplicate","1 0;","0 0;"),
        ("range","2 1 3;","2 1 6;"),
        ("partial","5 1 2;","")]:
        s.write_text(sol.read_text().replace(before,after))
        check(name,game,s,1)
    if len(sys.argv)>1:
        rng=random.Random(741)
        for k in range(30):
            n=k+1
            g.write_text(f"parity {n};\n"+"".join(
                f"{i} {rng.randrange(12)} {rng.randrange(2)} "+
                ",".join(map(str,rng.sample(range(n),rng.randint(1,min(n,4)))))+";\n"
                for i in range(n)))
            s.unlink(missing_ok=True)
            subprocess.run([sys.argv[1],g,s],check=True,capture_output=True,timeout=15)
            check(f"oink-{k}",g,s,0)
