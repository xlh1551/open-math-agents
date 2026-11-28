"""Generate the lookup tables and finite proof modules from the packed binary inverse."""
from pathlib import Path
root=Path(__file__).resolve().parent

def write_table(b,rec,allwords):
    s=['import TensorPackedLookup',f'namespace TensorModularMinor.Fast{b}','set_option maxRecDepth 12000']
    for tag,col in zip(['x','y','z'],zip(*rec['factors'])):
     s+=['def '+tag+' : Array Nat := #['+', '.join(map(str,col))+']']
    def table(name,arg,answers):
     return [f'private def {name} (n : ℕ) : ℕ :=', f'  match {arg} with']+[f'  | {j} => {ans}' for j,ans in enumerate(answers)]+['  | _ => 0','']
    base=[]
    for idx in range(0,len(allwords),16):
     name=f'block{idx//16}'
     s+=table(name,'n % 16',allwords[idx:idx+16])
     base.append(f'{name} n')
    mids=[]
    for idx in range(0,len(base),16):
     name=f'page{idx//16}'
     s+=table(name,'n / 16 % 16',base[idx:idx+16])
     mids.append(f'{name} n')
    top=table('word','n / 256',mids)
    top[0]=top[0].replace('private def','def')
    s+=top+[f'end TensorModularMinor.Fast{b}','']
    (root/f'TensorTable{b}.lean').write_text('\n'.join(s))

def target_text(b,r):
    return f"""∃ X : Fin {r} → Fin 6 → ℂ, ∃ Y : Fin {r} → Fin {b} → ℂ, ∃ Z : Fin {r} → Fin {b+1} → ℂ,
    ∀ T : Fin 6 → Fin {b} → Fin {b+1} → ℂ, ∃ u : Fin {r} → Fin 6 → ℂ,
    ∃ v : Fin {r} → Fin {b} → ℂ, ∃ w : Fin {r} → Fin {b+1} → ℂ, ∀ i j k, T i j k =
      ∑ t, (u t i*(Y t j*Z t k) + X t i*(v t j*Z t k) + X t i*(Y t j*w t k)) := spans_of_lookup 6 {b} {b+1} {r} x y z word certificate

#print axioms certificate
#print axioms spans
end TensorModularMinor.Fast{b}
"""

def write_certificates():
    modules=['TensorModularMinor','TensorBinaryCheck','TensorPacked','TensorData6','TensorSeed6','TensorData7','TensorSeed7','TensorPackedLookup']
    def build(name,source):
        (root/(name+'.lean')).write_text(source)
        modules.append(name)
    for b,r in [(20,56),(21,59)]:
        c=b+1
        name=f'TensorTable{b}'
        modules.append(name)
        opts='set_option maxRecDepth 12000\nset_option maxHeartbeats 10000000\nset_option Elab.async false\nset_option exponentiation.threshold 4096\n'
        ns=f'TensorModularMinor.Fast{b}'
        prefix=f'packedRowFn 6 {b} {c} {r} x y z word'
        groups=[]
        for i in range(6):
            per_i=[]
            for j0 in range(0,b,4):
                name=f'TensorRows{b}I{i}J{j0}'
                src=f'import TensorTable{b}\nnamespace {ns}\n'+opts
                for j in range(j0,min(j0+4,b)):
                    src+=f'\ntheorem row{i}_{j} : ∀ k : Fin {c},\n    {prefix} {i} {j} k = 2^(rowIndex (({i}:Fin 6),({j}:Fin {b}),k)) := by decide +kernel\n'
                src+=f'\nend {ns}\n'
                build(name,src)
                per_i.append(name)
            name=f'TensorLayer{b}I{i}'
            src='import Mathlib.Tactic.FinCases\n'+''.join('import '+m+'\n' for m in per_i)+f'namespace {ns}\n'+opts
            src+=f'\ntheorem layer{i} : ∀ j : Fin {b}, ∀ k : Fin {c},\n    {prefix} {i} j k = 2^(rowIndex (({i}:Fin 6),j,k)) := by\n  intro j k\n  fin_cases j\n'
            src+=''.join(f'  · exact row{i}_{j} k\n' for j in range(b))+f'end {ns}\n'
            build(name,src)
            groups.append(name)
        name=f'TensorVerified{b}'
        src=''.join('import '+m+'\n' for m in groups)+f'namespace {ns}\n'+opts
        src+=f'\ntheorem certificate : ∀ i : Fin 6, ∀ j : Fin {b}, ∀ k : Fin {c},\n    {prefix} i j k = 2^(rowIndex (i,j,k)) := by\n  intro i j k\n  fin_cases i\n'
        src+=''.join(f'  · exact layer{i} j k\n' for i in range(6))
        rest=target_text(b,r)
        rest=rest.replace('spans_of_packed','spans_of_lookup').replace(' x y z W certificate',' x y z word certificate').replace('TensorModularMinor.Seed', 'TensorModularMinor.Fast')
        build(name,src+'\ntheorem spans : '+rest)
    (root/'modules.txt').write_text('\n'.join(modules)+'\n')
