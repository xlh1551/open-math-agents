import SapDependency009

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {H i k p : ℕ}

-- Binary powering and its certificate are adapted from LotusPower.
def adoPow (a n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | i+1, k =>
    let t := adoPow a n i (k/2)
    (t*t*(if k%2=0 then 1 else a))%n

theorem ado_pow (a n : ℕ) (low : k<2^i) :
    adoPow a n i k ≡ a^k [MOD n] := by
  induction i generalizing k with
  | zero =>
    rw [pow_zero] at low
    rw [show k=0 by omega,adoPow,pow_zero]
  | succ i ih =>
    rw [pow_succ] at low
    have l := ih (k:=k/2) (by omega)
    rw [adoPow]
    apply (Nat.mod_modEq _ _).trans
    by_cases z : k%2=0
    · rw [if_pos z,mul_one]
      simpa only [←pow_add,show k/2+k/2=k by omega] using l.mul l
    · rw [if_neg z]
      have ll := (l.mul l).mul_right a
      rw [←pow_add,←pow_succ,show k/2+k/2+1=k by omega] at ll
      exact ll

-- The v=2 case of SolidagoPowers.sld_even_power in natural congruences.
-- Use Fermat directly as in PeonySign since 2*(p/2)=p-1 for odd p.
theorem ado_even_power (pp : p.Prime) (op : Odd p) :
    2^(p-1) ≡ 1 [MOD p] :=
  Nat.ModEq.pow_card_sub_one_eq_one pp (Nat.coprime_two_left.mpr op)

theorem ado_fermat (hp : H.Prime) (big : 2<H) (room : H-1<2^k) :
    adoPow 2 H k (H-1)%H=1 := by
  have f := ado_even_power hp (hp.odd_of_ne_two (by omega))
  have md := (ado_pow 2 H room).trans f
  change adoPow 2 H k (H-1)%H=1%H at md
  rwa [Nat.mod_eq_of_lt (show 1<H by omega)] at md

-- A nonzero entry supplies a proper divisor. Zero selects the base-2 test.
def adoReject (k H p : ℕ) : Bool :=
  if p=0 then decide (2<H ∧ H-1<2^k ∧ adoPow 2 H k (H-1)%H≠1)
  else decide (1<p ∧ p<H ∧ H%p=0)

theorem ado_reject (yes : adoReject k H p=true) : ¬H.Prime := by
  intro hp
  unfold adoReject at yes
  split at yes
  · rw [decide_eq_true_eq] at yes
    exact yes.2.2 (ado_fermat hp yes.1 yes.2.1)
  · rw [decide_eq_true_eq] at yes
    have := hp.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero yes.2.2)
    omega

#print axioms ado_pow
#print axioms ado_even_power
#print axioms ado_fermat
#print axioms ado_reject

end FiveSeedForest
