import AlyssumDyadic
import AlyssumMass

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {B D Z M δ N r m a b p : ℕ} {A C : Finset ℕ} {W : Finset (ℕ×ℕ)}

noncomputable def alyG (r Z : ℕ) : ℚ := ∑ A∈alyFamily (2^(31*r)) Z,alnMass A

def AlyCover (Z : ℕ) : Prop := ∀ p : ℕ, p.Prime → p≤2^64 → p∣Z

theorem aly_euler_pos (Z : ℕ) : 0<alyEuler Z := by
  apply prod_pos
  intro p hp
  have lt : (1:ℚ)<p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  exact sub_pos.mpr ((div_lt_iff₀ (by linarith : (0:ℚ)<p)).mpr (by simpa using lt))

theorem aly_high (cover : AlyCover Z) (ha : A∈alyFamily D Z) (hp : p∈A) :
    2^64<p := by
  have h := aly_prime ha hp
  exact lt_of_not_ge fun le => h.2 (cover p h.1 le)

theorem aly_one (r : ℕ) (cover : AlyCover Z) : 1≤alyG r Z := by
  have empty := aly_empty (show 0<(2:ℕ)^(31*r) by positivity) Z
  have nn (A : Finset ℕ) (ha : A∈alyFamily (2^(31*r)) Z) : 0≤alnMass A := by
    apply prod_nonneg
    intro p hp
    exact (aln_density ((show 3<(2:ℕ)^64 by decide).trans (aly_high cover ha hp))).1.le
  simpa only [alnMass,prod_empty,alyG] using single_le_sum nn empty

theorem aly_lower (r : ℕ) (zp : 0<Z) (cover : AlyCover Z) :
    20*(r:ℚ)*alyEuler Z ≤ alyG r Z := by
  apply le_trans _ (aly_mass (D:=2^(31*r)) (B:=2^64) (by decide) zp cover)
  apply mul_le_mul_of_nonneg_right _ (aly_euler_pos Z).le
  have h := aly_dyadic (31*r)
  push_cast at h ⊢
  linarith only [h,Nat.cast_nonneg (α:=ℚ) r]

theorem aly_union (ha : A∈alyFamily D Z) (hc : C∈alyFamily D Z) :
    (∏ p∈A∪C,p)≤D^2 := by
  have pos : 0<∏ p∈A∩C,p := prod_pos fun p hp => (aly_prime ha (mem_inter.mp hp).1).1.pos
  calc
    _ ≤ (∏ p∈A∪C,p)*(∏ p∈A∩C,p) := Nat.le_mul_of_pos_right _ pos
    _ = (∏ p∈A,p)*(∏ p∈C,p) := prod_union_inter
    _ ≤ D^2 := by rw [sq]; exact Nat.mul_le_mul (aly_product ha) (aly_product hc)

theorem aly_size (r : ℕ) : ((2:ℕ)^(31*r))^2 ≤ 2^(64*r) := by
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem aly_width (cover : AlyCover Z)
    (ha : A∈alyFamily (2^(31*r)) Z) (hc : C∈alyFamily (2^(31*r)) Z) :
    (A∪C).card≤r := by
  have h : ((2:ℕ)^64)^(A∪C).card ≤ 2^(64*r) := by
    rw [←prod_const]
    refine le_trans ?_ ((aly_union ha hc).trans (aly_size r))
    apply prod_le_prod'
    intro p hp
    exact (mem_union.mp hp).elim (fun h => (aly_high cover ha h).le)
      (fun h => (aly_high cover hc h).le)
  rw [←pow_mul] at h
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h
  omega

#print axioms aly_euler_pos
#print axioms aly_high
#print axioms aly_one
#print axioms aly_lower
#print axioms aly_union
#print axioms aly_size
#print axioms aly_width

end FiveSeedForest
