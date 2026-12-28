import Protea53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

variable {a b p lo top j c u v r s : ℕ}

/-- A proposed cutoff only for the last dyadic exponent. In that branch
the remaining budget is 13. Use a lower bound on the child's radius. -/
def pytSkip (j u v lo top c : ℕ) : Bool :=
  let r := olvRadius 13 (u*top) 12 377
  (j-c == 13) && decide (top ≤ r) &&
    (v*(2^500+1)*r*(lo+1)).blt (u*2^500*(r-13)*lo)

theorem pyt_ratio (small : lo ≤ p) (ok : b*(lo+1) < a*lo) :
    b*(p+1) < a*p := by
  have le : b ≤ a := le_of_not_gt (fun bad =>
    ok.not_ge (Nat.mul_le_mul bad.le (Nat.le_succ lo)))
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le small
  rw [Nat.add_right_comm lo d 1, Nat.mul_add b (lo+1), Nat.mul_add a]
  exact Nat.add_lt_add_of_lt_of_le ok (Nat.mul_le_mul_right _ le)

theorem pyt_grow (small : r ≤ s) (ok : b*r < a*(r-13)) :
    b*s < a*(s-13) := by
  have le : b ≤ a := le_of_not_gt (fun bad =>
    ok.not_ge (Nat.mul_le_mul bad.le (Nat.sub_le r 13)))
  have room : 13 ≤ r := by
    by_contra! none
    rw [Nat.sub_eq_zero_of_le none.le, mul_zero] at ok
    exact Nat.not_lt_zero _ ok
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le small
  rw [show r+d-13 = r-13+d by omega, Nat.mul_add b, Nat.mul_add a]
  exact Nat.add_lt_add_of_lt_of_le ok (Nat.mul_le_mul_right _ le)

/-- Even with cancellation in the child ratio, the actual radius
dominates the proposed one and meets the exact power test. -/
theorem pyt_radius (le : a ≤ b) (room : 13 ≤ olvRadius 13 b 12 377) :
    olvRadius 13 b 12 377 ≤ olvRadius 13 a 12 377 ∧
      a * olvRadius 13 a 12 377 ≤ 2^377 := by
  have mono : Nat.log2 (a-1) ≤ Nat.log2 (b-1) := by
    by_cases z : a-1 = 0
    · rw [z]
      exact Nat.zero_le _
    apply (Nat.le_log2 (by omega : b-1 ≠ 0)).mpr
    exact ((Nat.le_log2 z).mp le_rfl).trans (by omega)
  have cap : a ≤ 2^(Nat.log2 (a-1)+1) := by
    by_cases z : a-1 = 0
    · have pos := Nat.two_pow_pos (Nat.log2 (a-1)+1)
      omega
    have strict : a-1 < 2^(Nat.log2 (a-1)+1) :=
      lt_of_not_ge fun h => (Nat.not_succ_le_self _) ((Nat.le_log2 z).mpr h)
    omega
  simp only [olvRadius, if_neg (by decide : ¬ (13:ℕ) ≤ 12),
    show (13:ℕ)-12 = 1 by decide, Nat.div_one] at room ⊢
  have bound : Nat.log2 (b-1)+1 ≤ 377 := by
    by_contra! none
    rw [Nat.sub_eq_zero_of_le none.le] at room
    exact (by decide : ¬ (13:ℕ) ≤ 2^min 120 0) room
  constructor
  · exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  apply le_trans (Nat.mul_le_mul_right _ cap)
  rw [←pow_add]
  exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)

theorem pyt_reduce (ok : b*(2^500+1)*r < a*2^500*(r-13)) :
    (olvReduce a b).2*(2^500+1)*r < (olvReduce a b).1*2^500*(r-13) := by
  apply Nat.lt_of_mul_lt_mul_left (a := Nat.gcd a b)
  simp only [olvReduce, ←mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right a b),
    Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)]
  exact ok

/-- Every candidate at this last exponent already passes the first
tier tried by phxOrr. The proof works before any primality filter. -/
theorem pyt_tier (skip : pytSkip j u v lo top c = true)
    (low : lo ≤ p) (high : p+1 ≤ top) :
    let z := olvReduce (u*p) (v*(p+1))
    olvTier (p+1) (j-c) z.1 z.2 12 377 = true := by
  intro z
  simp only [pytSkip,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Nat.blt_eq] at skip
  obtain ⟨⟨budget,big⟩,price⟩ := skip
  let r := olvRadius 13 (u*top) 12 377
  have first : v*(p+1)*(2^500+1)*r < u*p*2^500*(r-13) := by
    calc
      _ = v*(2^500+1)*r*(p+1) := by ac_rfl
      _ < u*2^500*(r-13)*p := pyt_ratio low price
      _ = _ := by ac_rfl
  have room : 13 ≤ r := by
    by_contra! none
    rw [Nat.sub_eq_zero_of_le none.le,mul_zero] at first
    exact Nat.not_lt_zero _ first
  have den : z.1 ≤ u*top :=
    (Nat.div_le_self (u*p) _).trans (Nat.mul_le_mul_left _ (by omega))
  let R := olvRadius 13 z.1 12 377
  obtain ⟨(grow : r ≤ R),power⟩ := pyt_radius den room
  have good : z.2*(2^500+1)*R < z.1*2^500*(R-13) := pyt_reduce (pyt_grow grow first)
  simp only [budget,olvTier,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  refine ⟨?_, Or.inr ⟨⟨⟨high.trans (big.trans grow),by omega⟩,room.trans grow⟩,?_⟩⟩
  · simpa only [show (13:ℕ)-12 = 1 by decide, pow_one] using power
  rw [olvCompare,Nat.blt_eq]
  change (p+1+1)*R*(z.2*(2^500+1)) < (p+1+1-0)*(R-13)*(z.1*2^500)
  rw [Nat.sub_zero, mul_assoc, mul_assoc (p+1+1), mul_comm R,
    mul_comm (R-13)]
  exact Nat.mul_lt_mul_of_pos_left good (Nat.succ_pos _)

#print axioms pyt_ratio
#print axioms pyt_grow
#print axioms pyt_radius
#print axioms pyt_reduce
#print axioms pyt_tier

end FiveSeedForest
