"""Compile the source in dependency order with the active pinned Mathlib Lean environment."""
from pathlib import Path
import os,subprocess,sys
root=Path(__file__).resolve().parent
files={path.stem:path for path in root.glob('*.lean')}
done=set()
env=dict(os.environ)
env['LEAN_PATH']=str(root)+os.pathsep+env.get('LEAN_PATH','')
def check(module):
    if module in done:return
    source=files[module]
    for line in source.read_text().splitlines():
        if line.startswith('import '):
            name=line.split()[1]
            if name in files:check(name)
    subprocess.run(['lean','-j1','-o',module+'.olean',source.name],cwd=root,env=env,check=True)
    done.add(module)
for module in sys.argv[1:] or ['SevenVerified7','SevenVerified8','SevenVerified11','SevenVerified18','TensorTernaryGeometry']:
    check(module)
