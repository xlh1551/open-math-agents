"""Generate the finite Lean inputs. Requires the hexadecimal words written by check_borders.py."""
from pathlib import Path
import json, hashlib
w=v=Path(__file__).resolve().parent
modules = ['TensorRectGrowth','TensorRadix','TensorPrimeLift','TensorSixGrowth','TensorBorderGeometry','TensorBorderRect','TensorCountNecessary','TensorSixPropagation']
def build(name, src=None):
    f=v/(name+'.lean')
    if src is not None and (not f.exists() or f.read_text()!=src): f.write_text(src)
    if not f.exists(): raise FileNotFoundError(f)
    if name not in modules: modules.append(name)


def table(name,words):
    def tab(key,arg,answers,public=False):
        return [('' if public else 'private ')+f'def {key} (x : ℕ) : ℕ :=',f'  match {arg} with']+[f'  | {i} => {t}' for i,t in enumerate(answers)]+['  | _ => 0','']
    out=[];base=[]
    for i in range(0,len(words),16):
        key=name+'Block'+str(i//16)
        out+=tab(key,'x%16',words[i:i+16]);base.append(key+' x')
    lvl=[]
    for i in range(0,len(base),16):
        key=name+'Page'+str(i//16)
        out+=tab(key,'x/16%16',base[i:i+16]);lvl.append(key+' x')
    return '\n'.join(out+tab(name,'x/256',lvl,True))
for m in [6,7,20,21]:
    ns=f'TensorBorder.Data{m}'; n=24*m+36
    ws=(w/f'tensor-border-words-{m}.txt').read_text().splitlines()
    qs=(w/f'tensor-border-quotients-{m}.txt').read_text().splitlines()
    header='set_option maxRecDepth 16000\nset_option maxHeartbeats 10000000\nset_option Elab.async false\n'
    name=f'TensorBorderData{m}'
    build(name,'import TensorRadix\nnamespace '+ns+'\n'+header+table('word',ws)+'\n'+table('quotient',qs)+'\nend '+ns+'\n')
    for key,length,lim in [('word',len(ws),32),('quotient',len(qs),1048576)]:
        modules=[];batch=16
        for lo in range(0,length,batch):
            size=min(batch,length-lo)
            mn=f'Border{m}{key.title()}At{lo}';modules.append(mn)
            src=f'import {name}\nnamespace {ns}\n{header}theorem {key}Digits{lo} : ∀ i : Fin {size}, TensorRadix.smallDigits 67108864 {lim} {n} ({key} ({lo}+i.val)) = true := by decide +kernel\nend {ns}\n'
            build(mn,src)

def lookup(key,vs):
    branches=[]
    for start in range(0,len(vs),16):
        branches.append(f'private def {key}Part{start//16} (i : ℕ) : ℕ :=\n  match i%16 with\n'+''.join(f'  | {k} => {hex(q)}\n' for k,q in enumerate(vs[start:start+16]))+'  | _ => 0\n')
    return '\n'.join(branches)+f'\ndef {key} (i : ℕ) : ℕ :=\n  match i/16 with\n'+''.join(f'  | {j} => {key}Part{j} i\n' for j in range(len(branches)))+'  | _ => 0\n'

def mk(m):
    d=json.loads((w/f'tensor-prime-border-{m}.json').read_text());r=len(d['base']);n=24*m+36
    ns=f'TensorBorder.Data{m}'
    src=f'import TensorBorderData{m}\nimport TensorBorderGeometry\nnamespace {ns}\n'
    for label,pts in [('new',d['extra']),('old',d['base'])]:
        for i,axis in enumerate(['X','Y','Z']):
            vals=[sum(x<<(5*k) for k,x in enumerate(pt[i])) for pt in pts]
            src+='\n'+lookup(label+axis,vals)
    coords=[f'(fun t j => ({label}{axis} t >>> (5*j))%32)' for label in ['new','old'] for axis in ['X','Y','Z']]
    src+='\ndef points : Points := ⟨'+',\n  '.join(coords)+'⟩\n'
    src+=f'''
def productCheck (i : ℕ) : Bool :=
  let s := atRow points {m} {r} i
  (decide (sparseDot s (fun _ => 1 : _ → ℕ)*32 < 67108864)) &&
    (sparseDot s (fun j => word j.val) == 67108864^i + 31*quotient i)
end {ns}
'''
    f=v/f'TensorBorderPoints{m}.lean'
    if not f.exists() or f.read_text()!=src:f.write_text(src)
    for lo in range(0,n,8):
        src=f'import TensorBorderPoints{m}\nnamespace {ns}\nset_option maxRecDepth 16000 in\nset_option maxHeartbeats 10000000 in\ntheorem productAt{lo} : ∀ i : Fin {min(8,n-lo)}, productCheck ({lo}+i.val) = true := by decide +kernel\nend {ns}\n'
        f=v/f'Border{m}ProductAt{lo}.lean'
        if not f.exists() or f.read_text()!=src:f.write_text(src)
for m in [6,7,20,21]: mk(m)

def glue(fn,blocks):
    if len(blocks)==1:return blocks[0]
    d=len(blocks)//2
    i,k,a=glue(fn,blocks[:d]);j,l,b=glue(fn,blocks[d:])
    return i,k+l,f'(mergeRange {fn} {i} {k} {l} {a} {b})'
group='''import TensorBorderRect
namespace TensorBorder
def spanRange (P : ℕ → Prop) (s n : ℕ) := ∀ j : Fin n, P (s+j.val)
theorem mergeRange (P : ℕ → Prop) (s k l : ℕ) (a : spanRange P s k) (b : spanRange P (s+k) l) :
    spanRange P s (k+l) := by
  intro j
  by_cases h : j.val<k
  · exact a ⟨j.val,h⟩
  · have e := b ⟨j.val-k,by omega⟩
    simpa only [show s+k+(j.val-k)=s+j.val by omega] using e
end TensorBorder
'''
build('TensorBorderRanges',group)
for m in [6,7,20,21]:
    r={6:15,7:18,20:56,21:59}[m];nr=24*m+36;nc=6*(2*m+11)+4*r
    build(f'TensorBorderPoints{m}')
    imports=['TensorBorderRanges']; combined=[]
    for kind,size,batch,pr,pred in [('Word',nc,16,'wordDigits',f'fun s => TensorRadix.smallDigits 67108864 32 {nr} (word s) = true'),('Quotient',nr,16,'quotientDigits',f'fun s => TensorRadix.smallDigits 67108864 1048576 {nr} (quotient s) = true'),('Product',nr,8,'productAt','fun s => productCheck s = true')]:
        groups=[]
        for lo in range(0,size,batch):
            mod=f'Border{m}{kind}At{lo}';build(mod)
            imports.append(mod)
            groups.append((lo,min(batch,size-lo),pr+str(lo)))
        P='('+pred+')';term=glue(P,groups)[2]
        combined.append(f'theorem all{kind} : spanRange {P} 0 {size} := {term}\n')
    ns=f'TensorBorder.Data{m}'
    src=''.join('import '+n+'\n' for n in imports)+'namespace '+ns+'\nset_option maxRecDepth 20000\nset_option maxHeartbeats 10000000\n'+'\n'.join(combined)
    src+=f'''
theorem rect : CriticalTensor.RectBorder 6 {m} ({m}+1) 2 {r} 6 := by
  apply rect_of_onto points {m} {r}
  · decide +kernel
  · apply onto_of_certificate points {m} {r} word quotient
    · intro j; change TensorRadix.smallDigits 67108864 32 {nr} (word j.val) = true
      simpa only [Nat.zero_add] using allWord j
    · intro i; change TensorRadix.smallDigits 67108864 1048576 {nr} (quotient i.val) = true
      simpa only [Nat.zero_add] using allQuotient i
    · intro i
      have eq : productCheck i.val = true := by simpa only [Nat.zero_add] using allProduct i
      simp only [productCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at eq
      exact eq.1
    · intro i
      have eq : productCheck i.val = true := by simpa only [Nat.zero_add] using allProduct i
      simp only [productCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at eq
      exact eq.2
#print axioms rect
end {ns}
'''
    build(f'TensorBorderVerified{m}',src)


modules.extend(['TensorSixAll','TensorMergedH3'])
(w/'modules.txt').write_text('\n'.join(modules)+'\n')
manifest=(w/'generated.sha256')
if manifest.is_file():
    for line in manifest.read_text().splitlines():
        digest, name = line.split('  ',1)
        if hashlib.sha256((w/name).read_bytes()).hexdigest() != digest:
            raise RuntimeError('Generated input differs from verified source: '+name)
print('Prepared',len(modules),'Lean inputs, including the four geometric borders.')
