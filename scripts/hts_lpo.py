import json, os, sys, time, subprocess, concurrent.futures as cf, re
D='results/hts_analysis/lpo'
os.makedirs(D,exist_ok=True)
F=[tuple(x) for x in json.load(open('results/hts_analysis/falsifiable.json'))]
def vamp(f,t,o): return ['vampire',f,'--mode','casc','--question_answering','plain','--proof','tptp','-t',str(t),'--term_ordering',o]
jobs=[]
for v,p in F:
    jobs.append(('exist',v,p,'results/hts/%s/problems/%s.p'%(v,p)))
    jobs.append(('ground',v,p,'results/hts_analysis/ground/problems/%s.%s.p'%(v,p)))
def run(j):
    kind,v,p,f=j
    t0=time.time()
    out='%s/%s.%s.%s.vampire_lpo.out'%(D,kind,v,p)
    try: r=subprocess.run(vamp(f,60,'lpo'),stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=65).stdout.decode('utf-8','replace')
    except subprocess.TimeoutExpired: r='TIMEOUT'
    open(out,'w').write(r)
    res={'kind':kind,'variant':v,'prop':p,'time':round(time.time()-t0,2),'theorem':'SZS status Theorem' in r,'output':out}
    if kind=='exist' and res['theorem']:
        c=subprocess.run(['bin/hs2fol','cex',f,out,'--prover','vampire'],stdout=subprocess.PIPE,stderr=subprocess.STDOUT).stdout.decode()
        m=re.search(r'HS2FOL-VERIFY: (\S+)',c); res['verified']=m.group(1) if m else None
        m=re.search(r'HS2FOL-CEX: (.*)',c); res['cex']=m.group(1) if m else None
    return res
with cf.ThreadPoolExecutor(2) as ex: res=list(ex.map(run,jobs))
json.dump(res,open(D+'/lpo.json','w'),indent=1)
print('done')
