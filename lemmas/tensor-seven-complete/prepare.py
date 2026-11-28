from pathlib import Path
import hashlib,re,subprocess,sys,zipfile
p=Path(__file__).resolve().parent
with zipfile.ZipFile(p/'lean-inputs.zip') as z:
    for member in z.namelist():
        assert re.fullmatch(r'[A-Za-z0-9]+\.lean',member)
        (p/member).write_bytes(z.read(member))
subprocess.run(['c++','-std=c++20','-O3','ternary-right-inverse.cpp','-o','ternary-right-inverse'],cwd=p,check=True)
for script,argv in [('verify-seven-ternary-inverse.py',['39']),('generate_pages.py',['39']),('generate_border.py',[])]:
    subprocess.run([sys.executable,p/script,*argv],cwd=p,check=True)
for line in (p/'sources.sha256').read_text().splitlines():
    digest,name=line.split('  ',1)
    assert hashlib.sha256((p/name).read_bytes()).hexdigest()==digest,name
print('Every source matches the exact kernel input.')
