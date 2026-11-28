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
for mod in ['TensorSliceBlock', 'TensorSliceBlockMatrix', 'TensorSliceBlockJoin', 'TensorSliceBlockNumeric', 'TensorSliceBlockReindex', 'TensorSliceBlockCount', 'TensorSliceBlockInduction', 'SliceBlockN3P3K0Data', 'SliceBlockN3P3K0', 'SliceBlockN3P3K2Data', 'SliceBlockN3P3K2', 'SliceBlockN4P4K1Data', 'SliceBlockN4P4K1', 'SliceBlockN4P4K3Data', 'SliceBlockN4P4K3', 'SliceBlockN5P5K0Data', 'SliceBlockN5P5K0', 'SliceBlockN5P5K2Data', 'SliceBlockN5P5K2', 'SliceBlockN6P6K1Data', 'SliceBlockN6P6K1', 'SliceBlockN6P6K3Data', 'SliceBlockN6P6K3', 'SliceBlockN5P4K0Data', 'SliceBlockN5P4K0', 'SliceBlockN5P4K2Data', 'SliceBlockN5P4K2', 'SliceBlockN6P4K1Data', 'SliceBlockN6P4K1', 'SliceBlockN6P4K3Data', 'SliceBlockN6P4K3', 'TensorAllSliceGrowth']:
    subprocess.run(['lean','-j1','-o',mod+'.olean',mod+'.lean'],cwd=root,env=env,check=True)
