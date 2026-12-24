import os,sys,subprocess,csv,time
from pathlib import Path
src=Path(os.environ['EVE_SRC']).resolve()
d=Path(__file__).resolve().parent
(d/'logs').mkdir(exist_ok=True)
with (d/'rerun.csv').open('x') as out:
    w=csv.writer(out,lineterminator=chr(10))
    w.writerow(['model','tool','run','wall_seconds','answer'])
    for n in range(2,8):
        for kind in ['fg','gf']:
            name=f'gifford{n}-{kind}'
            rml=src/f'experiments/gifford_enash{n}.rml' if kind=='fg' else d/(name+'.rml')
            for r in range(1,4):
                for tool in ['CGES','EVE']:
                    c=tool=='CGES'
                    cmd=[os.getenv('CGES','cges'),'--game',d/(name+'.json'),'--rg-solver','GRAPH_SEARCH'] if c else [sys.executable,'main.py','e',rml]
                    env=dict(os.environ)
                    if c:
                        env['JAVA_TOOL_OPTIONS']='-Xmx12g -XX:ActiveProcessorCount=4'
                    log=d/'logs'/f'{name}-{tool}-{r}'
                    with log.open('wb') as f,log.with_suffix('.err').open('wb') as err:
                        start=time.monotonic()
                        p=subprocess.run(['timeout','-k','5','120' if n<=6 else '1800',*cmd],cwd=d if c else src,stdout=f,stderr=err,env=env)
                        elapsed=time.monotonic()-start
                    msg=log.read_text().strip()
                    if p.returncode:
                        row=[name,tool,r,round(elapsed,6),'TIMEOUT' if p.returncode==124 else 'ERROR']
                        print(row,flush=True)
                        w.writerow(row)
                        out.flush()
                        continue
                    assert not p.returncode, log
                    if c:
                        assert 'Solving took' in log.with_suffix('.err').read_text()
                        yes=bool(msg)
                    else:
                        assert 'is satisfied in some NE' in msg or 'is not satisfied in any NE' in msg
                        yes='is satisfied in some NE' in msg
                    row=[name,tool,r,round(elapsed,6),'YES' if yes else 'NO']
                    print(row,flush=True)
                    w.writerow(row)
                    out.flush()
                    assert yes==(kind=='gf')
