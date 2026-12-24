"""Run with the EVE Python environment and EVE_SRC pointing at eve-py/src."""
import os, sys, json, itertools, subprocess
from pathlib import Path
src = Path(os.environ["EVE_SRC"]).resolve()
root = Path(__file__).resolve().parent
if len(sys.argv)==1:
    for n in range(2,9):
        for kind in ['fg','gf']:
            subprocess.run([sys.executable,__file__,str(n),kind],check=True,cwd=src)
    sys.exit()
sys.path.insert(0,str(src))
import main as eve
import spot
n,kind=int(sys.argv[1]),sys.argv[2]
name=f'gifford{n}-{kind}'
rml=(src/f'experiments/gifford_enash{n}.rml').read_text()
if kind=='gf':
    rml=rml.split('property')[0]+'property\n:: G F (s0);\n'
    (root/(name+'.rml')).write_text(rml)
eve.yacc.parse(rml)
graph=eve.Arena2LTS(eve.modules)
ids=range(1,n+1)
agents={f'RM{i}':dict(goal=f'G F (s{i} & X s0)',payoff='?',actions=['no','yes']) for i in ids}
states={}
for j in range(n+1):
    moves=[]
    for votes in itertools.product([0,1],repeat=n):
        if j and not votes[j-1]:
            continue
        target=1 if not j else 0 if j==n or sum(votes)>n//2 else j+1
        moves.append(dict(actions=dict(zip(agents,['yes' if v else 'no' for v in votes])),to=f's{target}'))
    states[f's{j}']=dict(labels=[f's{j}'],transitions=moves)
goal='G F s0' if kind=='gf' else 'F G !('+' | '.join(list(states)[1:])+')'
model=dict(name=name,type='explicit',ap=list(states),goal=goal,agents=agents,arena=dict(initial='s0',states=states))
path=root/(name+'.json')
path.write_text(json.dumps(model,indent=2)+'\n')
m=json.loads(path.read_text())
assert len(eve.modules)==n
for i,mod in zip(ids,eve.modules):
    assert mod[1]=={f'RM{i}'} and mod[2]=={f'v{i}'}
    assert spot.are_equivalent(spot.formula(next(iter(mod[5]))),spot.formula(m['agents'][f'RM{i}']['goal']))
assert spot.are_equivalent(spot.formula(eve.propFormula[0]),spot.formula(m['goal']))
labels=graph.vs['label']
assert labels[0]==[m['arena']['initial']]
assert sorted(labels)==sorted(s['labels'] for s in m['arena']['states'].values())
actual=[(labels[e.source][0],sorted(e['direction'] or []),labels[e.target][0]) for e in graph.es]
expected=[(s,sorted('v'+k[2:] for k,v in t['actions'].items() if v=='yes'),t['to']) for s,d in m['arena']['states'].items() for t in d['transitions']]
assert sorted(actual)==sorted(expected), (name,len(actual),len(expected))
print(name,len(labels),len(actual),'OK')
