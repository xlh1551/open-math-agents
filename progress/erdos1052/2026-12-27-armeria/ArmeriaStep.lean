import ArmeriaRank

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n t a b c f p q : ℕ} {S : Finset ℕ}

theorem arm_lift (split : t=5*f+2) (low : 3≤f) (cut : f≤a^c)
    (big : 13≤p) (ih : a≤p^(2^b)) : t≤p^(2^(c+b)) := by
  have pos : 0<p := by omega
  have cost : 2^b*c+1≤2^(c+b) := calc
    _ ≤ 2^b*c+2^b := Nat.add_le_add_left (Nat.one_le_pow _ _ (by decide)) _
    _ = 2^b*(c+1) := (Nat.mul_succ _ _).symm
    _ ≤ 2^b*2^c := Nat.mul_le_mul_left _ Nat.lt_two_pow_self
    _ = 2^(c+b) := by rw [←pow_add,add_comm b c]
  have pay : t≤f*p := calc
    _ ≤ f*13 := by omega
    _ ≤ f*p := Nat.mul_le_mul_left _ big
  calc
    t ≤ f*p := pay
    _ ≤ (p^(2^b))^c*p := Nat.mul_le_mul_right _ (cut.trans (Nat.pow_le_pow_left ih _))
    _ = p^(2^b*c+1) := by rw [pow_succ,pow_mul]
    _ ≤ p^(2^(c+b)) := Nat.pow_le_pow_right pos cost

theorem arm_step (D : Data n S) (seed : AphSeed n S t) (big : 13≤t)
    (res : t%6=1) (qp : q.Prime) (eq : 2^t+1=3*q) :
    q∈anchorForest n S ∧ 0<oddCost S {q} ∧
      ∃ a : ℕ,a<t ∧ a.Prime ∧ 13≤a ∧ a%6=1 ∧ AphSeed n S a ∧
        ∀ p b : ℕ,13≤p → a≤p^(2^b) → t≤p^(2^((ordinaryChildren (anchorForest n S) q).card+b)) := by
  obtain ⟨qm,paid,f,split,low,fr,seven,all,child,sub⟩ := arc_branch D seed big res qp eq
  obtain ⟨a,ap,dv,high⟩ := arm_peak (show 1<f by omega)
  have small := Nat.le_of_dvd (by omega : 0<f) dv
  have ra := all a dv
  have ne : a≠7 := fun h => seven (h ▸ dv)
  have two := ap.two_le
  have odd : Odd f := Nat.odd_iff.mpr (by omega)
  have cut := (arm_power ap.pos odd (aph_squarefree D child (by omega)) high).trans
    (Nat.pow_le_pow_right ap.pos (card_le_card sub))
  exact ⟨qm,paid,a,by omega,ap,by omega,ra,aph_restrict child odd dv,
    fun _ _ h u => arm_lift split low cut h u⟩

#print axioms arm_lift
#print axioms arm_step

end FiveSeedForest
