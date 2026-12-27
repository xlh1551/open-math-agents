import YellowbellsSign

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

attribute [local irreducible] mhnPrior_quillAll tclZeros tclAll uroAll uroShiftAll vlsAll whgAll xrhIAll xrhFAll

def YblFamily (B e j p K : ℕ) : Prop :=
  2*j≤e ∧ ∃ r L m t b : ℕ, p.Prime ∧ e=p*r ∧
    m<2^(b+1) ∧ t<2^(b+1) ∧ XrhPeriod p L b K B ∧
    r=m*L+t ∧ t≤6 ∧ elmDistance e (2*j)≤Nat.log 2 p+K ∧ t≤Nat.log 2 p+K

theorem ybl_mem {E : Finset ℕ} (bad : PoppyBad e d)
    (fam : YblFamily B e (bayWidth d) p K) (base : 1≤R) (large : 64*R≤e)
    (fail : e+elmDistance e (2*bayWidth d)+15<4*bayHeight d+(2*Nat.log 2 p+2*K+19)) :
    e%2^R∈xrhJoint R T U V k E A J X Y B := by
  have width : R≤bayWidth d := by
    have := (quill_facts bad).2.2.2.1
    unfold elmDistance at this
    omega
  obtain ⟨low,r,L,m,t,b,pp,fac,mb,tb,per,shift,cap,du,dt⟩ := fam
  have period : L=p-1 ∨ ∃ D, WhgPeriod p D L := by
    rcases per with ⟨rfl,_⟩|⟨D,H,_⟩
    · exact Or.inl rfl
    exact Or.inr ⟨D,H⟩
  obtain ⟨ot,q,data,s,sg,hit⟩ := ybl_lower bad rfl low pp fac period shift cap du dt fail
  apply mem_union_left
  rcases per with ⟨rfl,eq⟩|⟨D,H,db,bb,eq⟩
  · have old := uro_shift_word bad data fac shift base width mb tb eq sg hit
    exact mem_union_left _ (mem_union_left _ (mem_union_right _ old))
  have old := whg_word (neg:=false) bad data fac H shift base width ot mb db tb bb eq sg hit
  exact mem_union_right _ (mem_union_left _ old)

#print axioms ybl_mem

end FiveSeedForest
