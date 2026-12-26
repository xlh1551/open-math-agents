import EricaLarge

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem erc_exclude (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 68≤t) (phase : (t%4=3 ∧ e%4=3 ∧ l=3) ∨ (t%4=0 ∧ e%4=1 ∧ l=7))
    (ah : t/2≤k) (cap : k≤t-1) (fit : t-1≤k+w) (dep : w+2≤t-1)
    (le : s≤t-2) (table : ercTable w s l=false) :
    jsnTop d (bayWidth d) (bayHeight d) k≠2^k := by
  intro head
  obtain ⟨r,lo,hi,low,sum,res⟩ := erc_start bad H tp head ah cap fit
  have pair : (r%15=0 ∧ pavC d (t-1)%15=l ∧ pavY d m t%15=0) ∨
      (r%15=l ∧ pavC d (t-1)%15=0 ∧ pavY d m t%15=l) := by
    rcases phase with ⟨ht,he,rfl⟩|⟨ht,he,rfl⟩
    · exact res.1 ht he
    exact res.2.1 ht he
  have path := erc_path (s:=s) (i:=0) bad H tp low sum dep lo hi (by omega)
  simp only [pow_zero,Nat.mod_one] at path
  have hit : ercTable w s l=true := by
    rw [ercTable,Bool.or_eq_true]
    rcases pair with ⟨rr,cc,bb⟩|⟨rr,cc,bb⟩
    · rw [rr,cc,bb] at path
      exact Or.inl path
    rw [rr,cc,bb] at path
    exact Or.inr path
  exact Bool.noConfusion (hit.symm.trans table)

theorem erc_three (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 68≤t) (tr : t%4=3) (er : e%4=3) :
    jsnTop d (bayWidth d) (bayHeight d) (t-11)≠2^(t-11) := by
  exact erc_exclude bad H tp (Or.inl ⟨tr,er,rfl⟩)
    (by omega) (by omega) (by omega) (by omega) (by omega) erc_ten

theorem erc_later (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 132≤t) (tr : t%4=3) (er : e%4=3) :
    jsnTop d (bayWidth d) (bayHeight d) (t-15)≠2^(t-15) := by
  exact erc_exclude bad H (by omega) (Or.inl ⟨tr,er,rfl⟩)
    (by omega) (by omega) (by omega) (by omega) (by omega) erc_fourteen

theorem erc_zero (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 68≤t) (tr : t%4=0) (er : e%4=1) :
    jsnTop d (bayWidth d) (bayHeight d) (max (t-36) (t/2))≠2^(max (t-36) (t/2)) := by
  exact erc_exclude bad H tp (Or.inr ⟨tr,er,rfl⟩)
    (by omega) (by omega) (by omega) (by omega) (by omega) erc_thirty_five

#print axioms erc_exclude
#print axioms erc_three
#print axioms erc_later
#print axioms erc_zero

end FiveSeedForest
