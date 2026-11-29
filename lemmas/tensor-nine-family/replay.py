from pathlib import Path
import os,sys,subprocess,tarfile,re,hashlib,json
base=Path(__file__).resolve().parent
dst=base/'replay';dst.mkdir(exist_ok=True)
for fn in ['generators.tar.xz','sources.tar.xz']:
    with tarfile.open(base/fn) as t:t.extractall(dst,filter='data')
for m in (32,51,104):subprocess.run([sys.executable,dst/str(m)/'generate.py',dst],check=True)
for line in (base/'audit.txt').read_text().splitlines():
    if re.fullmatch(r'[0-9a-f]{64}  [A-Za-z0-9_]+\.lean',line):
        h,k=line.split('  ');assert hashlib.sha256((dst/k).read_bytes()).hexdigest()==h,k
env=dict(os.environ,LEAN_PATH=str(dst)+os.pathsep+os.environ.get('LEAN_PATH',''))
done=set()
def build(m):
    if m in done:return
    f=dst/(m+'.lean')
    for stmt in re.findall(r'^(?:(?:public|private|meta) )*import(?: all)?\s+([^\n]+)',f.read_text(),re.M):
        for dep in stmt.split('--')[0].split():
            if (dst/(dep+'.lean')).is_file():build(dep)
    subprocess.run(['lean','-j1','-o',m+'.olean',f.name],cwd=dst,env=env,check=True)
    done.add(m)
build('NineFullFamily')
