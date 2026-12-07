import json, os, subprocess, sys, concurrent.futures as cf
sys.path.insert(0, '/home/claude/haskelltofol/scripts')
from run_provers import run_one, HS2FOL
R=json.load(open('/home/claude/haskelltofol/results/hts_int/provers.json'))
N=json.load(open('/home/claude/haskelltofol/results/hts/provers.json'))
ver=lambda r: r.get('verified')=='VERIFIED'
iv={(r['variant'],r['prop']) for r in R if ver(r)}
nv={(r['variant'],r['prop']) for r in N if r['prover']=='vampire' and ver(r)}
ill={(r['variant'],r['prop']) for r in R if r.get('ill_typed')}
S=sorted((nv-iv)|ill|(iv-nv))
out='/home/claude/haskelltofol/results/hts_nat_polyeq'
for v in sorted({v for v,_ in S}):
    d=os.path.join(out,v); os.makedirs(os.path.join(d,'problems'),exist_ok=True); os.makedirs(os.path.join(d,'outputs'),exist_ok=True)
    subprocess.run([HS2FOL,'translate','/home/claude/haskelltofol/benchmarks/hts/%s/Spec.hs'%v,'-o',os.path.join(d,'problems'),'--poly-eq'],stdout=subprocess.DEVNULL)
def run(j):
    v,p=j
    r=run_one(p,'vampire',os.path.join(out,v,'problems',p+'.p'),os.path.join(out,v),60); r['variant']=v; return r
res=[]
with cf.ThreadPoolExecutor(2) as ex:
    for r in ex.map(run,S):
        print(r['variant'],r['prop'],r['time'],r['verified'],r.get('ill_typed') or r.get('counterexample') or '',flush=True); res.append(r)
json.dump(res,open(out+'/provers.json','w'),indent=1)
