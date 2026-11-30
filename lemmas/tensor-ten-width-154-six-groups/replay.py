from pathlib import Path
import re,os,tarfile,sys,subprocess,hashlib
here=Path(__file__).resolve().parent
dst=here/'replay';dst.mkdir(exist_ok=True)
for name in ['sources.tar.xz','witnesses.tar.xz']:
    with tarfile.open(here/name) as t:t.extractall(dst,filter='data')
subprocess.run([sys.executable,dst/'generate.py',dst],check=True)
env=dict(os.environ,LEAN_PATH=str(dst)+os.pathsep+os.environ.get('LEAN_PATH',''))
for line in (here/'audit.txt').read_text().splitlines():
    if not re.fullmatch(r'[a-f0-9]{64}  [A-Za-z0-9_]+\.lean',line):continue
    h,k=line.split('  ');p=dst/k
    assert hashlib.sha256(p.read_bytes()).hexdigest()==h,k
    subprocess.run(['lean','-j1','-DElab.async=false','-o',p.stem+'.olean',k],cwd=dst,env=env,check=True)
