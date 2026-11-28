"""Rebuild the checked tensor chart modules with the current Lean/Mathlib environment."""
from pathlib import Path
import hashlib,io,json,lzma,os,subprocess,sys,tarfile
p=Path(__file__).resolve().parent
dest=Path(sys.argv[1]).resolve() if len(sys.argv)>1 and sys.argv[1]!='--check-sources' else p/'chart-build'
dest.mkdir(exist_ok=True,parents=True)
manifest=json.loads((p/'sources.json').read_text())
packed=b''.join(part.read_bytes() for part in sorted(p.glob('dependencies.tar.xz.part*')))
with tarfile.open(fileobj=io.BytesIO(lzma.decompress(packed)),mode='r:') as tar:
    for mod,digest in manifest.items():
        assert mod.isidentifier()
        name=mod+'.lean'
        data=(p/name).read_bytes() if (p/name).exists() else tar.extractfile(name).read()
        assert hashlib.sha256(data).hexdigest()==digest,name
        (dest/name).write_bytes(data)
print(len(manifest),'verified Lean sources',flush=True)
if '--check-sources' not in sys.argv:
    env=dict(os.environ,LEAN_PATH=str(dest)+':'+os.environ.get('LEAN_PATH',''))
    for n in manifest:
        subprocess.run(['lean','-j1','-o',n+'.olean',n+'.lean'],cwd=dest,env=env,check=True)
