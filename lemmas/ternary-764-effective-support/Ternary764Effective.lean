import Ternary764Bounded
import Ternary764Denominators
open Finset
namespace Ternary764
set_option maxRecDepth 16000
set_option exponentiation.threshold 1500

/-- The exponent is bounded explicitly in terms of the number of available primes. -/
theorem explicit_support {a k K : ℕ} {S : Finset ℕ}
    (H : Completion (2^a+1) k S) (size : S.card ≤ K) :
    a ≤ (K+1212)*2^(K+1) := by
  obtain ⟨T,sub,h,v,cap,eq⟩ := exact_component (Nat.succ_pos _) H
  have point : ∀ q ∈ T, 0 < q := fun q qm => (H.primes q (sub qm)).1.pos
  have norm := normalize_component point cap eq
  have fresh : 2^a ∉ T := by
    intro tm
    obtain ⟨prime,big⟩ := H.primes _ (sub tm)
    have dv := prime.dvd_of_dvd_pow (dvd_refl (2^a))
    have := Nat.le_of_dvd (by decide : 0<2) dv
    omega
  let I := insert (2^a) T
  have len : I.card ≤ K+1 := by
    unfold I
    rw [Finset.card_insert_of_notMem fresh]
    exact Nat.succ_le_succ ((Finset.card_le_card sub).trans size)
  have pos : ∀ q ∈ I, 0 < q := by
    intro q qm
    rcases Finset.mem_insert.mp qm with hq|qt
    · rw [hq]; positivity
    · exact point q qt
  have ii : ((3^764+1 : ℕ) : ℚ)*(∏q∈I,ratio q)=((2^(h-a)*3^v : ℕ) : ℚ) := by
    unfold I
    rw [Finset.prod_insert fresh]
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, mul_assoc] using norm
  have upper := denominator_bound (K+1) (K+1) (e:=1211) I le_rfl len
    (Nat.succ_pos _) (by decide +kernel) pos ii (2^a) (Finset.mem_insert_self ..)
  have ex : 1211+(K+1)=K+1212 := by omega
  rw [ex] at upper
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp upper

theorem no_small_completion {t d K : ℕ} (large : (K+1212)*2^(K+1)<8*2^t*d) :
    ∀ (S : Finset ℕ) (k : ℕ), S.card≤K → ¬Completion (binarySeed t d) k S := by
  intro S k size H
  exact (not_le_of_gt large) (explicit_support H size)

end Ternary764
