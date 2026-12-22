"""Assemble an independent Mathlib replay of exactly the needed arithmetic."""
from pathlib import Path
import hashlib, re, sys
out = Path(__file__).resolve().parent
root = out.parent
check = '--check' in sys.argv
sources = {}
def src(p):
    p = root/p
    data = p.read_bytes()
    sources[str(p.relative_to(root))] = hashlib.sha256(data).hexdigest()
    return data.decode()
def piece(family, name, start=None, stop=None):
    s = src(family+'/'+name+'.lean')
    s = s[s.index(start):] if start else s[re.search(r'^(theorem|def) ',s,re.M).start():]
    return s[:s.index(stop or '#print axioms')].strip()
def save(name,data):
    if check:
        assert (out/name).read_text()==data,name
    else:
        (out/name).write_text(data)
head = '''open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}
'''
imports = '''import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases'''
def module(m,imp,pieces):
    body='\n\n'.join([imp,head]+pieces)
    reports=['#print axioms '+t for t in re.findall(r'^theorem (\w+)',body,re.M)]
    save(m+'.lean',body+'\n\n'+'\n'.join(reports)+'\n\nend FiveSeedForest\n')
def find(family, name):
    candidates=[p for p in (root/family).glob('*.lean') if name in p.read_text()]
    assert len(candidates)==1,name
    return candidates[0].stem
module('AspenArithmetic',imports,[
    piece('elm',find('elm','def elmDistance '),'def elmDistance ','def ElmNear '),
    *[piece('yew',find('yew','theorem yew_'+t+' ')) for t in ('square','grid','power')],
    *[piece('alder',m) for m in src('alder/modules.txt').split() if m!='AlderWindow']])
module('AspenOrbit','import AspenArithmetic',[
    piece('hazel','HazelCatalan','theorem hazel_binomial','theorem hazel_base'),
    *[piece('hazel','Hazel'+m) for m in ('Rise','Stride','Orbit','Remainder')],
    piece('hazel','HazelParameters','theorem hazel_unit'),
    piece('hazel','HazelBlock',stop='theorem hazel_pattern'),
    piece('hazel','HazelDivisor',stop='theorem hazel_divisor')])
module('AspenStart','import AspenOrbit',[piece('aspen','Aspen'+m) for m in ('Catalan','Rise')])
# State the forest result over the exact earlier theorem signatures.
def local_def(family, name):
    needle='def '+name+' '
    s=src(family+'/'+find(family,needle)+'.lean')
    return ('  let '+name+' '+s.split(needle,1)[1].split('\n\n',1)[0].replace('\n','\n  '))
def after_avoid(family,name):
    needle='theorem '+name+' (avoid : ¬BirchAlternative k) :'
    t=src(family+'/'+find(family,needle)+'.lean').split(needle,1)[1].split(' := by',1)[0]
    return '  (¬BirchAlternative k →'+t+') →'
def forbid():
    s=src('willow/WillowRoot.lean').split('theorem willow_forbid ',1)[1].split(' := by',1)[0]
    s=re.sub(r'\((\w+) : ', r'(_\1 : ', s)
    return '  (∀{n d x w : ℕ} {S : Finset ℕ} '+s.replace(' : False',', False')+') →'
bridge='''theorem aspen_forest
    (Data : ℕ → Finset ℕ → Prop)
    (oddCost : Finset ℕ → Finset ℕ → ℕ)
    (sourceForest elmTree : ℕ → Finset ℕ → ℕ → Finset ℕ)
    (cedarWidth cedarHeight : ℕ → ℕ)
    (hueMersenne basinRoots braidCuts : Finset ℕ → Finset ℕ)
    (BirchAlternative : ℕ → Prop) (k : ℕ) :
'''+'\n'.join([local_def('anchor','anchorData'),local_def('cedar','CedarFree'),local_def('oak','OakPath'),
    after_avoid('yew','yew_uniform'),after_avoid('larch','larch_linear'),after_avoid('oak','oak_pair'),forbid()])+'''
  ¬BirchAlternative k →
    ∃b : ℕ,∀n S,anchorData k n S → b≤padicValNat 2 n →
      AspenInput (padicValNat 2 n) ∧
      ∀d c L : ℕ,2^(8*(2*L+2)^5)≤padicValNat 2 n →
        1<d → d∣2^padicValNat 2 n+1 → d<2^padicValNat 2 n+1 → padicValNat 2 n<2*c →
        L*2^c<elmDistance d (2^c)^2 := by
  intro anchorData CedarFree OakPath yew_uniform larch_linear oak_pair willow_forbid avoid
  obtain ⟨b,Y⟩ := yew_uniform avoid
  obtain ⟨l,L⟩ := larch_linear avoid
  obtain ⟨o,O⟩ := oak_pair avoid
  refine ⟨max b (max l o),?_⟩
  intro n S A high
  suffices input : AspenInput (padicValNat 2 n) from
    ⟨input, fun _ _ _ => aspen_divisor input⟩
  intro d f a c big large df split lt
  obtain ⟨q,eq,nine,_,first,second,_⟩ := Y n S d f a c A (by omega) big large df split lt
  refine ⟨q,nine,first,second,?_⟩
  intro cap
  obtain ⟨three,_,_,room⟩ := L n S d f a c q A (by omega) big large df split lt eq cap
  have width : q<2^(padicValNat 2 n/100) := by
    have := Nat.lt_two_pow_self (n:=padicValNat 2 n/100)
    omega
  rcases O n S d f a c q A (by omega) big large df split lt eq width with
    ⟨_,path,_⟩|⟨_,path⟩
  · exact (path.1.2.2.1 three).elim
  exact ⟨room,fun _ _ hit lo hi => willow_forbid A.1 path.1 path.2.2.2.1 hit lo hi⟩'''
module('AspenForest','import AspenDivisor',[bridge])
save('origins.sha256',''.join(f'{h}  {p}\n' for p,h in sorted(sources.items())))

