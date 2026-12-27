import Hebe41Range

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000

variable {s j q p : ℕ}

/-- The residue of s raised to the dyadic power with index j. -/
def hbeMod (s m : ℕ) : ℕ → ℕ
  | 0 => s % m
  | j+1 => hbeMod s m j ^ 2 % m

theorem hbe_mod (s m j : ℕ) : Nat.ModEq m (hbeMod s m j) (s^(2^j)) := by
  induction j with
  | zero =>
    rw [hbeMod, pow_zero, pow_one]
    exact Nat.mod_modEq _ _
  | succ j ih =>
    rw [hbeMod, pow_succ (2:ℕ) j, pow_mul]
    exact (Nat.mod_modEq _ _).trans (ih.pow 2)

theorem hbe_labels : ∀ s ∈ crlLabels 41, ∀ j ∈ List.range 89, hbeMin s ≤ j →
    hbeMod s 8 j = 1 ∧ ∀ p ∈ crlLabels 41, ¬p^2 ∣ hbeMod s (p^2) j + 3 :=
  by decide +kernel

theorem hbe_shift (sm : s ∈ crlLabels 41) (lo : hbeMin s ≤ j) (hi : j < 89) :
    s^(2^j) % 8 = 1 ∧ ∀ p ∈ crlLabels 41, ¬p^2 ∣ s^(2^j)+3 := by
  obtain ⟨one, rest⟩ := hbe_labels s sm j (List.mem_range.mpr hi) lo
  have step := hbe_mod s 8 j
  rw [one] at step
  refine ⟨step.symm, fun p pm hit => rest p pm ?_⟩
  exact (((hbe_mod s (p^2) j).add_right 3).dvd_iff (dvd_refl _)).mpr hit

def hbeStep (j : ℕ) : ℕ := 3*2^(j+1)

theorem hbe_small : ∀ s ∈ crlLabels 41, ∀ j ∈ List.range 20, hbeMin s ≤ j →
    ∀ i ∈ List.range (2^20 / hbeStep j),
      let q := hbeStep j * (i+1) + 1
      q ∣ hbeMod s q j + 1 → q = 12289 ∨ q = 147457 ∨ q = 307201 :=
  by decide +kernel

theorem hbe_order (pr : q.Prime) (ne : q ≠ 2) (hit : q ∣ s^(2^j)+1) :
    2^(j+1) ∣ q-1 := by
  let : Fact q.Prime := ⟨pr⟩
  have v := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at v
  have neg : (s : ZMod q)^(2^j) = -1 := add_eq_zero_iff_eq_neg.mp v
  have nz : (s : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity)] at neg
    simp at neg
  have full : orderOf (s : ZMod q) = 2^(j+1) := by
    apply orderOf_eq_prime_pow (p := 2) (n := j)
    · rw [neg]
      intro eq
      have two : ((2 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination -eq
      exact ne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff _ _).mp two))
    rw [pow_succ, pow_mul, neg]
    norm_num
  have dv := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  rw [full] at dv
  exact dv

theorem hbe_hit (sm : s ∈ crlLabels 41) (lo : hbeMin s ≤ j)
    (pr : q.Prime) (res : q%6 = 1) (hit : q ∣ s^(2^j)+1) (small : q < 2^20) :
    q = 12289 ∨ q = 147457 ∨ q = 307201 := by
  have dv := hbe_order pr (by omega) hit
  have low := pr.one_lt
  have bound := Nat.le_of_dvd (by omega : 0 < q-1) dv
  have jh : j < 20 := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
    (show 2^j < 2^20 by rw [pow_succ] at bound; omega)
  have both : hbeStep j ∣ q-1 := ((show Nat.Coprime 3 2 by decide).pow_right (j+1)).mul_dvd_of_dvd_of_dvd
    (by omega) dv
  obtain ⟨u, eu⟩ := both
  have up : 0 < u := Nat.pos_of_ne_zero (by intro eq; rw [eq, mul_zero] at eu; omega)
  have ub : u ≤ 2^20 / hbeStep j :=
    (Nat.le_div_iff_mul_le (by unfold hbeStep; positivity)).mpr (by rw [mul_comm, ←eu]; omega)
  have test := hbe_small s sm j (List.mem_range.mpr jh) lo
    (u-1) (List.mem_range.mpr (by omega))
  have eq : hbeStep j * (u-1+1) + 1 = q := by rw [Nat.sub_add_cancel up, ←eu]; omega
  dsimp only at test
  rw [eq] at test
  exact test ((((hbe_mod s q j).add_right 1).dvd_iff (dvd_refl q)).mpr hit)

#print axioms hbe_mod
#print axioms hbe_labels
#print axioms hbe_shift
#print axioms hbe_small
#print axioms hbe_order
#print axioms hbe_hit

end FiveSeedForest
