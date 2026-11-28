from pathlib import Path
import hashlib,runpy
w=Path(__file__).resolve().parent
runpy.run_path(str(w/"reconstruct_products.py"))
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
for m in [7,8,11,18]:
    ns=f'TensorFixedBorder.SevenData{m}'; n=7*(4*m+6)
    ws=(w/f'seven-border-words-{m}.txt').read_text().splitlines()
    qs=(w/f'seven-border-quotients-{m}.txt').read_text().splitlines()
    header='set_option maxRecDepth 16000\nset_option maxHeartbeats 10000000\nset_option Elab.async false\n'
    name=f'SevenBorderData{m}'
    (w/(name+'.lean')).write_text('import TensorRadix\nnamespace '+ns+'\n'+header+table('word',ws)+'\n'+table('quotient',qs)+'\nend '+ns+'\n')
for line in (w/'sources.sha256').read_text().splitlines():
    digest, name = line.split('  ',1)
    assert hashlib.sha256((w/name).read_bytes()).hexdigest()==digest, name
print('Every Lean input matches its kernel-checked source.')
