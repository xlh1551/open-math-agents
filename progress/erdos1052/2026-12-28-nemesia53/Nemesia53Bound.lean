import Nemesia53Table

namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {L p c e : ℕ} {zs : List ℕ} {R : List MyxRow}

theorem nmx_part (p : ℕ) : gerRep p (p+1) (nrxPart p) :=
  ⟨Nat.succ_pos p, by rw [Nat.cast_add, Nat.cast_one, nrxPart]⟩

theorem nmx_val (zs : List ℕ) (e : ℕ) : gerRep (nmxCell zs e) nmxScale (nmxVal zs e) :=
  ⟨Nat.two_pow_pos _, rfl⟩

theorem nmx_le {x y a d : ℕ} {r u : ℚ}
    (hx : gerRep x y r) (ha : gerRep a d u) (le : x*d ≤ y*a) : r ≤ u := by
  have yp : 0 < (y:ℚ) := by exact_mod_cast hx.1
  have dp : 0 < (d:ℚ) := by exact_mod_cast ha.1
  rw [←hx.2, ←ha.2, div_le_div_iff₀ yp dp, mul_comm (a:ℚ) (y:ℚ)]
  exact_mod_cast le

theorem nmx_base (le : nmxBaseTest L zs e) :
    nmxVal zs e ≤ nrxPart L^e * nrxFar :=
  nmx_le (nmx_val zs e)
    (ger_mul (ger_pow (nmx_part L) e) (ger_pow (nmx_part (2^28)) 11)) le

theorem nmx_step (le : nmxCell zs e * (p+1) ≤ p * nmxCell zs.tail (e-c)) :
    nmxVal zs e ≤ nrxPart p * nmxVal zs.tail (e-c) := by
  apply nmx_le (nmx_val zs e) (ger_mul (nmx_part p) (nmx_val zs.tail (e-c)))
  rw [←mul_assoc, mul_comm nmxScale]
  exact Nat.mul_le_mul_right _ le

/-- The local integer checks suffice for a rational lower bound on the
whole suffix. This holds for any method of constructing the packed rows. -/
theorem nmx_bound (ok : nmxTable L R zs = true) (small : e ≤ 50) :
    nmxVal zs e ≤ nerSuffix L R e := by
  induction R generalizing zs e with
  | nil =>
    rw [nerSuffix]
    exact nmx_base (nmx_nil ok small)
  | cons a R ih =>
    obtain ⟨p,c,C⟩ := a
    have tail := nmx_tail ok
    obtain ⟨skip, take⟩ := nmx_head ok small
    have first : nmxVal zs e ≤ nerSuffix L R e := by
      apply le_trans _ (ih tail small)
      apply nmx_le (nmx_val zs e) (nmx_val zs.tail e)
      rw [mul_comm nmxScale]
      exact Nat.mul_le_mul_right _ skip
    rw [nerSuffix]
    split_ifs with le
    · apply le_min first
      exact (nmx_step (take le)).trans (mul_le_mul_of_nonneg_left
        (ih tail ((Nat.sub_le e c).trans small)) (ner_part p))
    exact first

#print axioms nmx_part
#print axioms nmx_val
#print axioms nmx_le
#print axioms nmx_base
#print axioms nmx_step
#print axioms nmx_bound

end FiveSeedForest
