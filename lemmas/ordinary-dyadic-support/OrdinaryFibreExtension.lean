import OrdinaryPrimeIndexBound

namespace OrdinaryDyadicSupport
open Finset
set_option maxHeartbeats 1500000

/-- Spacing of a dyadic number with bounded odd part above a given rational U/W.
Here 1≤U/W. The inequality is stated with denominators cleared. -/
theorem prefix_spacing {k h U W B : ℕ} (wu : W≤U) (bp : 0<B)
    (strict : 2^k*U < 2^h*B*W) :
    2^k*U*B+2^k ≤ 2^h*B*W*B := by
  by_cases hk : h≤k
  · let K := 2^(k-h)
    have split : 2^k=2^h*K := by dsimp [K];rw [←pow_add];congr 1;omega
    rw [split] at strict ⊢
    have less : K*U<B*W := by
      apply Nat.lt_of_mul_lt_mul_left (a:=2^h)
      simpa only [Nat.mul_assoc] using strict
    have kb : K≤B := by
      by_contra! gt
      exact (Nat.not_le_of_gt less) (Nat.mul_le_mul gt.le wu)
    have gap := Nat.mul_le_mul_right B (Nat.succ_le_of_lt less)
    have sep : K*U*B+K ≤ B*W*B := by rw [Nat.succ_mul] at gap;omega
    simpa only [Nat.mul_add,Nat.mul_assoc] using Nat.mul_le_mul_left (2^h) sep
  · let K := 2^(h-k)
    have split : 2^h=2^k*K := by dsimp [K];rw [←pow_add];congr 1;omega
    rw [split] at strict ⊢
    have less : U<K*B*W := by
      apply Nat.lt_of_mul_lt_mul_left (a:=2^k)
      simpa only [Nat.mul_assoc] using strict
    have gap := Nat.mul_le_mul_right B (Nat.succ_le_of_lt less)
    have sep : U*B+1≤K*B*W*B := by rw [Nat.succ_mul] at gap;omega
    simpa only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] using Nat.mul_le_mul_left (2^k) sep

private theorem near_one_scaled {A M D : ℚ} (d8 : 8≤D) (aD : D≤A) (small : M≤1+2*(1/D)) :
    (A+1)*M ≤ A+5*A/D := by
  have dp : 0<D := by linarith
  have r := mul_le_mul_of_nonneg_left small (show 0≤A+1 by linarith)
  field_simp at r ⊢
  nlinarith only [r,d8,aD]

/-- Removing an already chosen finite prefix leaves another bounded prime
whenever the binary size exceeds the odd-part budget times the prefix numerator. -/
theorem extend_prefix {P C T S : Finset ℕ} (H : Data P C) {L k h v : ℕ} (cl : C.card≤L)
    (tP : T⊆P) (sT : S⊆T)
    (budget : 257^(v+1)*(∏p∈S,(p+1))≤257^(L+1)) (growth : denominator L≤2^k)
    (identity : ((2:ℚ)^k+1)*(∏p∈T,(1+1/(p:ℚ)))=2^h*257^(v+1)) :
    ∃p∈T \ S,p≤2^(cutoff L)+1 := by
  classical
  let R := T \ S
  let U := ∏p∈S,(p+1)
  let W := ∏p∈S,p
  let B := 257^(v+1)
  let A : ℚ := 2^k
  let D := denominator L
  let M : ℚ := ∏p∈R,(1+1/(p:ℚ))
  have wp : 0<W := prod_pos (fun p pm => by have := H.big p (tP (sT pm));omega)
  have wu : W≤U := Finset.prod_le_prod' (fun p (_:p∈S) => Nat.le_succ p)
  have bp : 0<B := by dsimp [B];positivity
  have Bq : 0<(B:ℚ) := by exact_mod_cast bp
  have Uq : 0<(U:ℚ) := by exact_mod_cast wp.trans_le wu
  have Wq : 0<(W:ℚ) := by exact_mod_cast wp
  have Ap : 0<A := by dsimp [A];positivity
  have sub : R⊆P := fun p pm => tP (mem_sdiff.mp pm).1
  have prod : (∏p∈S,(1+1/(p:ℚ)))=(U:ℚ)/W := by
    dsimp only [U,W]
    push_cast
    rw [←Finset.prod_div_distrib]
    apply prod_congr rfl
    intro p pm
    have h := H.big p (tP (sT pm))
    have nz : (p:ℚ)≠0 := by exact_mod_cast (by omega : p≠0)
    field_simp
  have ml : 1≤M := one_le_prod (fun p pm => le_add_of_nonneg_right (by positivity))
  have bal : (A+1)*(U:ℚ)*M=(2:ℚ)^h*(B:ℚ)*W := by
    rw [←Finset.prod_sdiff sT,prod] at identity
    change (A+1)*(M*((U:ℚ)/W))=(2:ℚ)^h*257^(v+1) at identity
    have bq : (B:ℚ)=(257:ℚ)^(v+1) := by dsimp only [B];norm_cast
    rw [←bq] at identity
    field_simp at identity
    linear_combination identity
  have strictQ : A*(U:ℚ)<(2:ℚ)^h*(B:ℚ)*W := by
    rw [←bal]
    have mult := mul_le_mul_of_nonneg_left ml (show 0≤(A+1)*(U:ℚ) by positivity)
    linarith
  have strict : 2^k*U<2^h*B*W := by dsimp only [A] at strictQ;exact_mod_cast strictQ
  have gap : A*(U:ℚ)*(B:ℚ)+A ≤ (2:ℚ)^h*(B:ℚ)*W*B := by
    dsimp only [A];exact_mod_cast prefix_spacing wu bp strict
  by_contra! large
  have sum := (sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => 1/(p:ℚ))
    (show R⊆above P (cutoff L) from fun p pm => mem_filter.mpr ⟨sub pm,large p pm⟩)
    (fun p _ _ => by positivity)).trans (cutoff_tail H cl).le
  have d8 : 8≤D := by
    change 8≤8*257^(L+1)
    have hp : 0<(257:ℕ)^(L+1) := by positivity
    omega
  have dr : (8:ℚ)≤D := by exact_mod_cast d8
  have dp : 0<(D:ℚ) := by linarith
  have AD : (D:ℚ)≤A := by dsimp only [D,A];exact_mod_cast growth
  have small := product_near_one R (fun p pm => by have := H.big p (sub pm);omega) sum
    (by apply (div_le_iff₀ dp).mpr;linarith : (1:ℚ)/D≤1/2)
  have close := near_one_scaled dr AD small
  change (A+1)*M ≤ A+5*A/D at close
  have need : 8*(B:ℚ)*U≤D := by
    dsimp only [D,denominator]
    exact_mod_cast (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 8 budget :
      8*B*U ≤ 8*257^(L+1))
  have strictLoss : (5*A/D)*(U:ℚ)*(B:ℚ)<A := by
    have bg : 5*(B:ℚ)*U<D := by nlinarith only [need,mul_pos Bq Uq]
    field_simp
    nlinarith only [bg]
  have last := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right close Uq.le) Bq.le
  rw [←bal] at gap
  linarith only [gap,strictLoss,last]

#print axioms prefix_spacing
#print axioms extend_prefix
end OrdinaryDyadicSupport
