import EricaParity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem erc_reach {A B : ℕ} (hi : r<2^22)
    (ok : ∀ j, j≤l → ercPass (r%2) j (A%2^j) (B%2^j) (r%2^j)=true)
    (le : i+s≤l) :
    ercTree (r%2) s i (A%2^i) (B%2^i) (r%2^i)=true := by
  induction s generalizing i with
  | zero =>
    rw [ercTree]
    exact ok _ le
  | succ s ih =>
    rw [ercTree,Bool.and_eq_true]
    obtain ⟨c,hc,ec⟩ := lav_child A i
    obtain ⟨b,hb,eb⟩ := lav_child B i
    have ch : ∃ z ∈ (if i<22 then [0,1] else [0]), r%2^(i+1)=r%2^i+2^i*z := by
      split
      · exact lav_child r i
      next ge =>
        have lt := hi.trans_le (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (Nat.le_of_not_gt ge))
        have lt' := lt.trans_le (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (Nat.le_succ i))
        exact ⟨0,by simp,by simp [Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt lt']⟩
    obtain ⟨z,hz,ez⟩ := ch
    refine ⟨ok _ (by omega),
      List.any_eq_true.mpr ⟨z,hz,List.any_eq_true.mpr ⟨c,hc,List.any_eq_true.mpr ⟨b,hb,?_⟩⟩⟩⟩
    have step := ih (i:=i+1) (by omega)
    rwa [ec,eb,ez] at step


theorem erc_mixed (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 124≤t) (tr : t%4=3) (er : e%4=1) :
    jsnTop d (bayWidth d) (bayHeight d) (t-23)≠2^(t-23) := by
  intro head
  obtain ⟨r,lo,hi,low,sum,res⟩ := erc_start (w:=22) bad H (by omega) head
    (by omega) (by omega) (by omega)
  obtain ⟨rr,cc,bb⟩ := res.2.2 tr er
  have ok : ∀ j, j≤122 → ercPass (r%2) j ((d-1)%2^j) (pavY d m t%2^j) (r%2^j)=true := by
    intro j le
    have node := erc_node (i:=j) bad H (by omega) low sum (by omega) lo hi (by omega)
    rw [rr,cc,bb] at node
    rw [ercPass,Bool.and_eq_true,Bool.and_eq_true]
    refine ⟨⟨?_,node⟩,erc_check bad _ _⟩
    by_cases eq : j=1
    · simp [eq]
    simp [eq]
  have hit := erc_reach (i:=0) (s:=122) hi ok (by decide)
  simp only [pow_zero,Nat.mod_one] at hit
  rcases (show r%2=0 ∨ r%2=1 by omega) with h|h <;> rw [h] at hit
  · exact Bool.noConfusion (hit.symm.trans erc_even)
  exact Bool.noConfusion (hit.symm.trans erc_odd)

#print axioms erc_reach
#print axioms erc_mixed

end FiveSeedForest
