#!/usr/bin/env python3
"""E with LPO and the Haskell precedence, without --conjectures-are-questions (proof only, no witness), on the falsifiable BST pairs."""
import json, subprocess, time, os, concurrent.futures as cf, re
F=json.load(open('results/hts_analysis/falsifiable.json'))
D='results/e_precedence/no_questions'; os.makedirs(D,exist_ok=True)
def run(vp):
    v,p=vp; f='results/hts/%s/problems/%s.p'%(v,p)
    prec=subprocess.run(['python3','scripts/precedence.py',f],stdout=subprocess.PIPE).stdout.decode().strip()
    t0=time.time()
    r=subprocess.run(['eprover','--auto','-tLPO4','--precedence='+prec,'--cpu-limit=60',f],stdout=subprocess.PIPE,stderr=subprocess.STDOUT).stdout.decode('utf-8','replace')
    t=time.time()-t0
    open('%s/%s.%s.out'%(D,v,p),'w').write(r)
    m=re.search(r'SZS status (\w+)',r)
    return {'variant':v,'prop':p,'time':round(t,2),'status':m.group(1) if m else None}
with cf.ThreadPoolExecutor(2) as ex: res=list(ex.map(run,[tuple(x) for x in F]))
json.dump(res,open(D+'/no_questions.json','w'),indent=1); print('done')
