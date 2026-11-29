import OddBinaryRepeatedIndices
namespace OddBinaryIndices

structure LayerRow where
  s : ℕ
  t : ℕ
  c : ℕ
  period : ℕ
  offset : ℕ
  deriving DecidableEq

def checkedRow (u : LayerRow) : Bool :=
  u.s.Prime && decide (5<u.s ∧ u.s≤250000) &&
  (decide (u.s%3=2) || FourEightSupplier.required.any (fun a => decide (u.s∣a+1))) &&
  decide (1<u.t ∧ 2^u.t%u.s=1 ∧ u.c^u.period%u.t=1 ∧
    (2^((u.c^u.offset%u.t)*u.c%u.t)+2^(u.c^u.offset%u.t)+2)%u.s=0)

theorem row_of_prime (u : LayerRow) (prime : u.s.Prime)
    (bounds : decide (5<u.s ∧ u.s≤250000)=true)
    (kind : (decide (u.s%3=2) || FourEightSupplier.required.any (fun a => decide (u.s∣a+1)))=true)
    (arith : decide (1<u.t ∧ 2^u.t%u.s=1 ∧ u.c^u.period%u.t=1 ∧
      (2^((u.c^u.offset%u.t)*u.c%u.t)+2^(u.c^u.offset%u.t)+2)%u.s=0)=true) : checkedRow u=true := by
  simp only [checkedRow,Bool.and_eq_true]
  exact ⟨⟨⟨decide_eq_true prime,bounds⟩,kind⟩,arith⟩

private theorem reduce_power {a t s x y : ℕ} (cycle : a^t ≡ 1 [MOD s]) (same : x≡y [MOD t]) :
    a^x ≡ a^y [MOD s] := by
  have reduce (z : ℕ) : a^z ≡ a^(z%t) [MOD s] := by
    calc
      a^z = a^(t*(z/t)+z%t) := by rw [Nat.add_comm,Nat.mod_add_div]
      _ = (a^t)^(z/t)*a^(z%t) := by rw [pow_add,pow_mul]
      _ ≡ 1^(z/t)*a^(z%t) [MOD s] := (cycle.pow _).mul_right _
      _ = a^(z%t) := by simp
  change x%t=y%t at same
  exact (reduce x).trans (same ▸ (reduce y).symm)

theorem row_obstruction {u : LayerRow} (ok : checkedRow u=true) {r k : ℕ}
    (rc : r%u.t=u.c) (kc : k%u.period=u.offset) : BlockedSupplier u.s ∧
    u.s∣2^(r^(k+1))+2^(r^k)+2 := by
  simp only [checkedRow,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at ok
  obtain ⟨⟨⟨sp,lo,cut⟩,kind⟩,tp,ct,cp,z⟩ := ok
  refine ⟨⟨sp,lo,cut,kind⟩,?_⟩
  have cmod : r ≡ u.c [MOD u.t] := rc ▸ (Nat.mod_modEq _ _).symm
  have kmod : k ≡ u.offset [MOD u.period] := kc ▸ (Nat.mod_modEq _ _).symm
  have slope : u.c^u.period ≡ 1 [MOD u.t] := by
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt tp] using cp
  have base : 2^u.t ≡ 1 [MOD u.s] := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt (show 1<u.s by omega)] using ct
  have exp := (cmod.pow k).trans (reduce_power slope kmod)
  have low : r^k ≡ (u.c^u.offset%u.t) [MOD u.t] := exp.trans (Nat.mod_modEq _ _).symm
  have high : r^(k+1) ≡ (u.c^u.offset%u.t)*u.c%u.t [MOD u.t] := by
    rw [pow_succ]
    exact (low.mul cmod).trans (Nat.mod_modEq _ _).symm
  have congr := ((reduce_power base high).add (reduce_power base low)).add_right 2
  exact Nat.modEq_zero_iff_dvd.mp (congr.trans z)

theorem pair_of_row {n r k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (mo : Odd (padicValNat 2 n))
    (rp : r.Prime) (dv : r^(k+1)∣padicValNat 2 n) (kp : 0<k)
    {u : LayerRow} (ok : checkedRow u=true) (rc : r%u.t=u.c) (kc : k%u.period=u.offset) :
    ∃ p q : ℕ, p≠q ∧ p∈largeBinary n ∧ q∈largeBinary n ∧
      orderOf (2:ZMod p)=2*r^(k+1) ∧ orderOf (2:ZMod q)=2*r^(k+1) := by
  obtain ⟨sup,bad⟩ := row_obstruction ok rc kc
  exact double_repeated_index h hs mo rp dv kp sup bad

end OddBinaryIndices
