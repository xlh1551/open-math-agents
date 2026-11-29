import OrdinaryReciprocalTail
namespace OrdinaryDyadicSupport
open Finset
set_option maxHeartbeats 1500000

def cutoff (E : ℕ) := 2*(9*(E+1)+64)
def denominator (E : ℕ) := 8*257^(E+1)

private theorem cube_le (k : ℕ) (big : 16≤k) : k^3≤2^k := by
  induction k,big using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ (2:ℕ)]
    have hh := Nat.mul_le_mul_right (k^2) hk
    have h1 := Nat.mul_le_mul_right k (show 1≤k by omega)
    nlinarith only [hh,h1,hk,ih]

theorem cutoff_tail {P C : Finset ℕ} (H : Data P C) {E : ℕ} (ce : C.card≤E) :
    tail P (cutoff E)<1/(denominator E:ℚ) := by
  let k := 9*(E+1)+64
  have k64 : 64≤k := by dsimp [k];omega
  have ck : C.card≤k := by dsimp [k];omega
  have cc := cube_le k (by omega)
  have first : 2*((2*k+2)*(C.card+2*k+4)+2)<2^k := by
    have a : 2*k+2≤3*k := by omega
    have b : C.card+2*k+4≤4*k := by omega
    have mul := Nat.mul_le_mul a b
    have step := Nat.mul_le_mul_right (k^2) k64
    have step2 := Nat.mul_le_mul k64 k64
    nlinarith only [cc,mul,step,step2]
  have lim : denominator E ≤ 2^k := by
    have le := Nat.pow_le_pow_left (by decide : 257≤2^9) (E+1)
    rw [←pow_mul] at le
    change 8*257^(E+1) ≤ 2^(9*(E+1)+64)
    rw [pow_add 2 (9*(E+1)) 64, Nat.mul_comm 8]
    exact Nat.mul_le_mul le (by decide : 8≤2^64)
  have dp : 0<denominator E := by unfold denominator; positivity
  have m := (Nat.mul_lt_mul_of_pos_right first dp).trans_le (Nat.mul_le_mul_left _ lim)
  refine (reciprocal_tail H (cutoff E)).trans_lt ?_
  unfold bound
  rw [div_lt_div_iff₀ (by positivity) (by exact_mod_cast dp)]
  have split : 2^(cutoff E)=2^k*2^k := by dsimp [cutoff,k];rw [two_mul,pow_add]
  rw [show cutoff E=2*k by rfl]
  have fin : 2*((2*k+2)*(C.card+2*k+4)+2)*denominator E < 2^(2*k) := by
    change _<2^(cutoff E);rw [split];exact m
  exact_mod_cast (by simpa using fin)

/-- A small reciprocal sum gives an upper bound for the entire finite Euler product. -/
theorem product_near_one (T : Finset ℕ) (pos : ∀p∈T,0<p) {d : ℚ}
    (small : ∑p∈T,1/(p:ℚ) ≤ d) (half : d≤1/2) :
    (∏p∈T,(1+1/(p:ℚ))) ≤ 1+2*d := by
  classical
  have stab (S : Finset ℕ) (pos : ∀p∈S,0<p) :
      (1-∑p∈S,1/(p:ℚ))*(∏p∈S,(1+1/(p:ℚ))) ≤ 1 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S nf ih =>
      have pp : 0<(p:ℚ) := by exact_mod_cast pos p (mem_insert_self ..)
      have sp := fun q (qm:q∈S) => pos q (mem_insert_of_mem qm)
      have ih := ih sp
      have sp0 : 0≤∑q∈S,1/(q:ℚ) := sum_nonneg fun q qm => by have := sp q qm;positivity
      have prod0 : 0≤∏q∈S,(1+1/(q:ℚ)) := prod_nonneg fun q qm => by have := sp q qm;positivity
      rw [sum_insert nf,prod_insert nf]
      have u0 : 0≤1/(p:ℚ) := by positivity
      have dif : (1-(1/(p:ℚ)+∑q∈S,1/(q:ℚ)))*(1+1/(p:ℚ))≤1-∑q∈S,1/(q:ℚ) := by
        nlinarith only [sq_nonneg (1/(p:ℚ)), mul_nonneg u0 sp0]
      rw [←mul_assoc]
      exact (mul_le_mul_of_nonneg_right dif prod0).trans ih
  have prod0 : 0≤∏q∈T,(1+1/(q:ℚ)) := prod_nonneg fun q qm => by have := pos q qm;positivity
  have lt1 : 0<1-d := by linarith
  have expr := ((mul_le_mul_of_nonneg_right (sub_le_sub_left small 1) prod0).trans (stab T pos))
  have sum0 : 0≤∑q∈T,1/(q:ℚ) := sum_nonneg fun q _ => by positivity
  have d0 : 0≤d := sum0.trans small
  have last : 1≤(1-d)*(1+2*d) := by nlinarith only [mul_nonneg d0 (show 0≤1-2*d by linarith)]
  exact (mul_le_mul_iff_right₀ lt1).mp (expr.trans last)

/-- Every forest of a sufficiently large prime-index factor contains a small
ordinary prime, with the cutoff independent of the index and of branching. -/
theorem small_descendant {P C T : Finset ℕ} (H : Data P C) {E k h v : ℕ} (cE : C.card≤E)
    (sub : T⊆P) (vE : v≤E) (growth : denominator E ≤ 2^k)
    (identity : ((2:ℚ)^k+1)*(∏p∈T,(1+1/(p:ℚ)))=2^h*257^(v+1)) :
    ∃ p∈T,p≤2^(cutoff E)+1 := by
  classical
  by_contra! large
  let D := denominator E
  have dp : 0<D := by dsimp [D,denominator];positivity
  have rp : 0<(D:ℚ) := by exact_mod_cast dp
  have sum := (sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => 1/(q:ℚ))
    (show T⊆above P (cutoff E) from fun q qm => mem_filter.mpr ⟨sub qm,large q qm⟩)
    (fun q _ _ => by positivity)).trans (cutoff_tail H cE).le
  have d8 : 8≤D := by
    change 8≤8*257^(E+1)
    have hp : 0<(257:ℕ)^(E+1) := by positivity
    omega
  have dr : (8:ℚ)≤D := by exact_mod_cast d8
  have prod := product_near_one T (fun q qm => by have := H.big q (sub qm);omega) sum
    (by apply (div_le_iff₀ rp).mpr;linarith : (1:ℚ)/D≤1/2)
  let A : ℚ := 2^k
  let M : ℚ := ∏p∈T,(1+1/(p:ℚ))
  have positive : 0<A := by dsimp [A];positivity
  have AD : (D:ℚ)≤A := by dsimp only [A,D];exact_mod_cast growth
  have ml : 1≤M := Finset.one_le_prod (fun p pm => le_add_of_nonneg_right (by positivity))
  change (A+1)*M=(2:ℚ)^h*257^(v+1) at identity
  have modGap : A + A/(257:ℚ)^(v+1) ≤ (2:ℚ)^h*257^(v+1) := by
    have strictQ : A<(2:ℚ)^h*257^(v+1) := by
      nlinarith only [identity,ml,positive,mul_nonneg positive.le (sub_nonneg.mpr ml)]
    have strict : (2:ℕ)^k<2^h*257^(v+1) := by dsimp [A] at strictQ;exact_mod_cast strictQ
    by_cases hk : h≤k
    · have eq : 2^k=2^h*2^(k-h) := by rw [←pow_add];congr 1;omega
      have less : 2^(k-h)<257^(v+1) := by rw [eq] at strict;exact Nat.lt_of_mul_lt_mul_left strict
      have lower := Nat.succ_le_of_lt less
      have oneP : (1:ℚ)≤(257:ℚ)^(v+1) := one_le_pow₀ (by norm_num)
      have lq : (2:ℚ)^(k-h)+1≤257^(v+1) := by exact_mod_cast lower
      have upper : (2:ℚ)^(k-h)/(257:ℚ)^(v+1)≤1 := (div_le_one (by positivity)).mpr (by linarith)
      have Ar : A=(2:ℚ)^h*2^(k-h) := by dsimp only [A];exact_mod_cast eq
      rw [Ar,mul_div_assoc,←mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · have pow := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (by omega : k≤h)
      have big := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤257) (by omega : 1≤v+1)
      have up : A/(257:ℚ)^(v+1)≤ A := div_le_self positive.le (one_le_pow₀ (by norm_num))
      change A≤_ at pow
      nlinarith only [up,pow,mul_nonneg positive.le (show 0≤(257:ℚ)^(v+1)-2 by norm_num at big;linarith),
        mul_nonneg (sub_nonneg.mpr pow) (show 0≤(257:ℚ)^(v+1) by positivity)]
  have den : 8*(257:ℚ)^(v+1)≤D := by
    have := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤257) (Nat.succ_le_succ vE)
    dsimp [D,denominator];push_cast;exact mul_le_mul_of_nonneg_left this (by norm_num)
  have G : (2:ℚ)^h*257^(v+1) ≤ A + 5*A/D := by
    change M ≤ 1+2*(1/(D:ℚ)) at prod
    have r := mul_le_mul_of_nonneg_left prod (show 0≤A+1 by positivity)
    rw [←identity]
    field_simp at r ⊢
    nlinarith only [r,dr,AD]
  have bad : 5*A/D < A/(257:ℚ)^(v+1) := by
    rw [div_lt_div_iff₀ rp (by positivity)]
    nlinarith only [mul_pos positive (show 0<(D:ℚ)-5*(257:ℚ)^(v+1) by linarith [show 0<(257:ℚ)^(v+1) by positivity])]
  linarith

#print axioms cutoff_tail
#print axioms small_descendant
end OrdinaryDyadicSupport
