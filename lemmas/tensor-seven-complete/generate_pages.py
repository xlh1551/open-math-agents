"""Generate Lean lookup modules from the independently verified ternary inverse."""
from pathlib import Path
import json
import sys

work = Path(__file__).resolve().parent
verify = work
def emit(name, source):
    file = verify/(name+'.lean')
    if not file.exists() or file.read_text()!=source:
        file.write_text(source)

for m in map(int,sys.argv[1:]):
    source = json.loads((work/f'tensor-seven-ternary-{m}.json').read_text())
    a,b,c,r = (source[k] for k in ('a','b','c','r'))
    n = a*b*c
    width = ((n+63)//64)*8
    table = [(0,0)]*((a+b+c)*r)
    with (work/f'seven-ternary-inverse-{m}.bin').open('rb') as fp:
        for col in source['minorColumns']:
            nz = int.from_bytes(fp.read(width),'little')
            neg = int.from_bytes(fp.read(width),'little')
            table[col] = nz^neg,neg
        assert not fp.read(1)
    prefix = f'SevenTernary{m}'
    namespace = 'TensorTernary.S'+str(m)
    pages=[]
    for start in range(0,len(table),128):
        page = start//128
        name = f'{prefix}Page{page}'
        lines = ['import TensorTernaryWords',f'namespace {namespace}']
        for start2 in range(start,min(start+128,len(table)),8):
            block = start2//8
            lines += [f'private def w{block} (s : ℕ) : Word :=', '  match s%8 with']
            lines += [f'  | {j} => ({p:#x},{q:#x})' for j,(p,q) in enumerate(table[start2:start2+8])]
            lines += ['  | _ => (0,0)']
        lines += [f'def page{page} (s : ℕ) : Word :=','  match s/8%16 with']
        lines += [f'  | {i} => w{idx//8} s' for i,idx in enumerate(range(start,min(start+128,len(table)),8))]
        lines += ['  | _ => (0,0)','end '+namespace]
        emit(name,'\n'.join(lines)+'\n')
        pages.append(name)
    src=''.join('import '+p+'\n' for p in pages)+'import TensorTernaryGeometry\nnamespace '+namespace+'\n'
    for axis,name in enumerate('xyz'):
        vals=[sum(digit<<(2*j) for j,digit in enumerate(p[axis])) for p in source['points']]
        src+=f'private def {name}Raw : Array ℕ := #['+','.join(map(hex,vals))+']\n'
        src+=f'def {name} (t i : ℕ) : ℕ := ({name}Raw[t]! >>> (2*i))%4\n'
    # Keep lookup depth low even at the largest format.
    for group in range(0,len(pages),8):
        src+=f'private def group{group//8} (s : ℕ) : Word :=\n  match s/128%8 with\n'
        src+=''.join(f'  | {j%8} => page{j} s\n' for j in range(group,min(group+8,len(pages))))
        src+='  | _ => (0,0)\n'
    src+='def word (s : ℕ) : Word :=\n  match s/1024 with\n'
    src+=''.join(f'  | {i//8} => group{i//8} s\n' for i in range(0,len(pages),8))
    src+='  | _ => (0,0)\nend '+namespace+'\n'
    emit(prefix+'Table',src)
    print(m,len(pages),'lookup modules',flush=True)
