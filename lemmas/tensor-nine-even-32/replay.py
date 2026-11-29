from pathlib import Path
import hashlib,os,re,subprocess,sys,tarfile
base=Path(__file__).resolve().parent
dst=base/'replay';dst.mkdir(exist_ok=True)
with tarfile.open(base/'sources.tar.xz') as arc:
    arc.extractall(dst,filter='data')
for line in (base/'audit.txt').read_text().splitlines():
    if not re.fullmatch(r'[0-9a-f]{64}  [A-Za-z0-9_]+\.lean',line):continue
    digest,name=line.split('  ')
    assert hashlib.sha256((dst/name).read_bytes()).hexdigest()==digest
subprocess.run([sys.executable,base/'generate.py',dst],check=True)
env=dict(os.environ,LEAN_PATH=str(dst)+os.pathsep+os.environ.get('LEAN_PATH',''))
done=set()
def build(m):
    if m in done:return
    f=dst/(m+'.lean')
    for a in re.findall(r'^import (\w+)\s*$',f.read_text(),re.M):
        if (dst/(a+'.lean')).is_file():build(a)
    subprocess.run(['lean','-j1','-o',m+'.olean',f.name],cwd=dst,env=env,check=True)
    done.add(m)
build('NineEven32Rank');build('NineOdd51Propagation')
