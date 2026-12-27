import XanthorhizaWord
import XanthorhizaLog
import XanthorhizaJoint

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

attribute [local irreducible] mhnPrior_quillAll tclZeros tclAll uroAll uroShiftAll vlsAll whgAll xrhIAll xrhFAll

theorem xrh_mem {E : Finset ℕ} (bad : PoppyBad e d)
    (fam : XrhFamily B e (bayWidth d) p W K) (base : 1≤R) (large : 64*R≤e)
    (fail : e+W+15<4*bayHeight d+(2*Nat.log 2 p+2*K+19)) :
    e%2^R∈xrhJoint R T U V k E A J X Y B := by
  have width : R≤bayWidth d := by
    have := (quill_facts bad).2.2.2.1
    unfold elmDistance at this
    omega
  obtain ⟨upper,r,L,m,t,b,pp,fac,mb,tb,per,branch⟩ := fam
  have period : L=p-1 ∨ ∃ D, WhgPeriod p D L := by
    rcases per with ⟨rfl,_⟩|⟨D,H,_⟩
    · exact Or.inl rfl
    exact Or.inr ⟨D,H⟩
  rcases branch with ⟨shift,tt,cap,rfl⟩|⟨shift,_,_,rfl⟩
  · obtain ⟨ot,_,q,data,s,sg,hit⟩ := xrh_positive bad rfl upper pp fac period shift tt cap fail
    apply mem_union_left
    rcases per with ⟨rfl,eq⟩|⟨D,H,db,bb,eq⟩
    · have old := uro_shift_word bad data fac shift base width mb tb eq sg hit
      exact mem_union_left _ (mem_union_left _ (mem_union_right _ old))
    have old := whg_word (neg:=false) bad data fac H shift base width ot mb db tb bb eq sg hit
    exact mem_union_right _ (mem_union_left _ old)
  obtain ⟨ot,_,q,data,s,sg,hit⟩ := xrh_negative bad rfl upper pp fac period shift fail
  have ou : elmDistance e (2*bayWidth d)%2=1 := by
    have oe := (xrh_phase bad pp fac period m).1
    unfold elmDistance
    omega
  apply mem_union_right
  rcases per with ⟨rfl,eq⟩|⟨D,H,db,bb,eq⟩
  · exact mem_union_left _ (xrh_iword bad data fac shift base width ot ou mb tb eq sg hit)
  exact mem_union_right _ (xrh_fword bad data fac H shift base width ot ou mb db tb bb eq sg hit)

#print axioms xrh_mem

end FiveSeedForest
