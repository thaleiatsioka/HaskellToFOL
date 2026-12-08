import json, os, sys, time, subprocess, concurrent.futures as cf
sys.path.insert(0,'scripts')
from run_provers import PROVERS
D='results/hts_analysis/ground'
os.makedirs(D+'/outputs',exist_ok=True)
jobs=[(f[:-2],pv) for f in sorted(os.listdir(D+'/problems')) for pv in ['vampire','E','twee']]
def run(j):
    name,pv=j
    t0=time.time()
    out=D+'/outputs/%s.%s.out'%(name,pv)
    try:
        r=subprocess.run(PROVERS[pv](D+'/problems/'+name+'.p',60),stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=62).stdout.decode('utf-8','replace')
    except subprocess.TimeoutExpired:
        r='TIMEOUT'
    t=time.time()-t0
    open(out,'w').write(r)
    ok=('SZS status Theorem' in r) or ('RESULT: Theorem' in r)
    v,p=name.split('.',1)
    return {'variant':v,'prop':p,'prover':pv,'time':round(t,2),'proved':ok}
with cf.ThreadPoolExecutor(2) as ex:
    res=list(ex.map(run,jobs))
json.dump(res,open(D+'/ground.json','w'),indent=1)
print('done')
