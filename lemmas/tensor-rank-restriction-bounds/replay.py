from pathlib import Path
import os, hashlib, json, tarfile, io, subprocess
root=Path(__file__).resolve().parent
manifest=json.loads((root/'certificate-sources.json').read_text())
data=b''.join(f.read_bytes() for f in sorted(root.glob('certificates.tar.xz.part*')))
with tarfile.open(fileobj=io.BytesIO(data),mode='r:xz') as tar:
    for name,digest in manifest.items():
        assert name.isidentifier()
        src=tar.extractfile(name+'.lean').read()
        assert hashlib.sha256(src).hexdigest()==digest
        (root/(name+'.lean')).write_bytes(src)
env=dict(os.environ)
env['LEAN_PATH']=str(root)+os.pathsep+env.get('LEAN_PATH','')
for mod in list(manifest)+['TensorDimensionRestriction', 'TensorNearbyFormats', 'TensorGenericAnchorGrowth', 'TensorNineOddFrom9', 'TensorGenericParityExtension', 'TensorVerifiedGenericFrom14', 'TensorNewGenericAnchors']:
    subprocess.run(['lean','-j1','-o',mod+'.olean',mod+'.lean'],cwd=root,env=env,check=True)
