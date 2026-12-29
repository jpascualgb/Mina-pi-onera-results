from pathlib import Path
import os,subprocess,sys,hashlib,shutil,tempfile,re
base=Path(__file__).resolve().parent
tools=Path(sys.argv[1]).resolve()
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
with tempfile.TemporaryDirectory(dir=base) as temp:
 d=Path(temp)
 env={**os.environ,'LEAN_PATH':str(d),'LEAN_NUM_THREADS':'2','PATH':str(tools)+os.pathsep+os.environ['PATH']}
 def run(exe,*args,ok=True,output=None):
  r=subprocess.run([tools/(exe+('.exe' if os.name=='nt' else '')),*args],cwd=d,env=env,capture_output=True,timeout=240)
  if output:output.write_bytes(r.stdout)
  txt=((b'' if output else r.stdout)+r.stderr).decode('utf8','replace')
  print(exe,*args, 'exit',r.returncode,txt[:1600],flush=True)
  if (r.returncode==0)!=ok:raise RuntimeError('Fallo de control')
  return txt
 if '4.35.0' not in run('lean','--version'): raise ValueError('Versión')
 for n in ['Base', 'Blocks', 'Bounds', 'Context', 'Local', 'Global', 'Theorems', 'Pairs', 'Edit', 'Charge', 'Parity', 'Bound', 'Weights', 'Costs', 'Capacity', 'Match', 'Tag', 'Unpaid', 'SumPay', 'Three', 'Pairs3', 'Arithmetic', 'Zeros', 'Parity85', 'Budget85', 'Paths02', 'BoundP', 'Case03', 'B06Arithmetic', 'ChargeParity06', 'GraphInputs06', 'BridgeFinal06', 'Endpoint07', 'Four07']:
  src=n+'.lean'
  shutil.copyfile(base/src,d/src)
  print(src,digest(d/src),flush=True)
  s=(d/src).read_text(encoding='utf8')
  if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b',s):raise ValueError(src)
  txt=run('lean','-j2','-DwarningAsError=true','-o',n+'.olean',src)
  if 'sorryAx' in txt: raise ValueError(n)
  for m,th in [('Four07', 'Mine.fourDeletions')]:
   if n==m and not (f"'{th}' depends on axioms: [propext, Classical.choice, Quot.sound]" in txt or f"'{th}' does not depend on any axioms" in txt):raise ValueError(th)
 for module,name in [('Four07', 'Mine.fourDeletions')]:
  cert=d/'certificado.ndjson'
  run('leanexport',module,'--',name,output=cert)
  print('SHA256 certificado',digest(cert),'bytes',cert.stat().st_size,flush=True)
  for tool in ('leanchecker','leanchecker-paranoid'):
   run(tool,'--from-export',cert.name)
 print('OK · certificados comprobados',flush=True)



