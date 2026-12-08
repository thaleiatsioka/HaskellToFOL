cd /home/claude/haskelltofol
python3 - <<'PY'
import json, subprocess, concurrent.futures as cf
F=json.load(open('results/hts_analysis/falsifiable.json'))
def run(vp):
    v,p=vp
    o=subprocess.run(['/tmp/mincex-%s/MinCex'%v,'40','300',p],stdout=subprocess.PIPE).stdout.decode().strip()
    r=json.loads(o); r['variant']=v; return r
with cf.ThreadPoolExecutor(2) as ex:
    res=list(ex.map(run,F))
json.dump(res,open('results/hts_analysis/mincex.json','w'),indent=1)
PY
