import AlyssumScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {B D Z M δ N r m a b p : ℕ} {A C : Finset ℕ} {W : Finset (ℕ×ℕ)}

theorem aly_error {c : ℕ} (small : c≤2^(31*r)) (big : 2^(64*r)≤N) :
    (c:ℚ)^2*(3*N*2^r) ≤ (N:ℚ)^2*(3/2^r) := by
  have h : c^2*2^r*2^r≤N := by
    rw [mul_assoc,←pow_add]
    calc
      _ ≤ ((2:ℕ)^(31*r))^2*2^(r+r) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left small 2)
      _ = 2^(64*r) := by rw [←pow_mul,←pow_add,show 31*r*2+(r+r)=64*r by omega]
      _ ≤ N := big
  have hq : (c:ℚ)^2*2^r*2^r≤N := by exact_mod_cast h
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hq (show (0:ℚ)≤3*N by positivity)]

theorem aly_factor (ha : A∈alyFamily D Z) (hp : p∈A) : p≤D := by
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  exact (Nat.le_of_mem_primeFactors hp).trans (aly_free_mem (mem_filter.mp hb).1).2.1

theorem aly_sieve
    (cover : AlyCover Z) (md : M∣Z) (dd : δ∣Z)
    (big : 2^(64*r)≤N) (sub : W⊆alnBox N)
    (hits : ∀ z∈W, ∃ h : ℕ, h.Prime ∧ allmNorm (M*z.1,M*z.2+1)=4*h+δ ∧ 2^(31*r)<h) :
    (W.card:ℚ)*alyG r Z^2 ≤ (N:ℚ)^2*(alyG r Z+3/2^r) := by
  rw [mul_add]
  refine le_trans ?_ (add_le_add le_rfl (aly_error (aly_card (2^(31*r)) Z) big))
  refine aln_prime_sieve (M:=M) (δ:=δ) ?_ ?_ ?_ sub ?_
  · intro A ha p hp
    have h := aly_prime ha hp
    exact ⟨h.1,(show 3<(2:ℕ)^64 by decide).trans (aly_high cover ha hp),
      fun dv => h.2 (dvd_trans dv md),fun dv => h.2 (dvd_trans dv dd)⟩
  · intro A ha C hc
    exact (aly_union ha hc).trans ((aly_size r).trans big)
  · intro A ha C hc
    exact aly_width cover ha hc
  intro z hz
  obtain ⟨h,pr,eq,lt⟩ := hits z hz
  exact ⟨h,pr,eq,fun _ ha _ hp => (aly_factor ha hp).trans_lt lt⟩

theorem aly_count (zp : 0<Z)
    (cover : AlyCover Z) (md : M∣Z) (dd : δ∣Z)
    (big : 2^(64*r)≤N) (sub : W⊆alnBox N)
    (hits : ∀ z∈W, ∃ h : ℕ, h.Prime ∧ allmNorm (M*z.1,M*z.2+1)=4*h+δ ∧ 2^(31*r)<h) :
    20*(r:ℚ)*alyEuler Z*W.card ≤ (N:ℚ)^2*(1+3/2^r) := by
  have bound := aly_sieve cover md dd big sub hits
  have one := aly_one r cover
  have pos : 0<alyG r Z := zero_lt_one.trans_le one
  apply le_trans (mul_le_mul_of_nonneg_right (aly_lower r zp cover) (Nat.cast_nonneg W.card))
  apply le_of_mul_le_mul_right _ pos
  calc
    _ = (W.card:ℚ)*alyG r Z^2 := by ring
    _ ≤ _ := bound
    _ ≤ (N:ℚ)^2*(alyG r Z+3/2^r*alyG r Z) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) one)
    _ = _ := by ring

#print axioms aly_error
#print axioms aly_factor
#print axioms aly_sieve
#print axioms aly_count

end FiveSeedForest
