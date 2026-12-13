import json, subprocess, time, os, re, concurrent.futures as cf
F=json.load(open('results/hts_analysis/ground/no_questions/failures.json'))
D='results/hts_analysis/ground/no_questions'; os.makedirs(D,exist_ok=True)
def run(x):
    v,p,pv=x; f='results/hts_analysis/ground/problems/%s.%s.p'%(v,p)
    cmd=['vampire',f,'--mode','casc','-t','60'] if pv=='vampire' else ['eprover','--auto','--cpu-limit=60',f]
    t0=time.time()
    try: r=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=65).stdout.decode('utf-8','replace')
    except subprocess.TimeoutExpired: r='TIMEOUT'
    t=time.time()-t0
    open('%s/%s.%s.%s.out'%(D,v,p,pv),'w').write(r)
    m=re.search(r'SZS status (\w+)',r)
    res={'variant':v,'prop':p,'prover':pv,'time':round(t,2),'status':m.group(1) if m else 'none'}
    print(res,flush=True); return res
with cf.ThreadPoolExecutor(2) as ex: res=list(ex.map(run,F))
json.dump(res,open(D+'/ground_noq.json','w'),indent=1); print('done')
