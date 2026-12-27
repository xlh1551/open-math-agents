import AubrietaGraph

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {p q r : ℕ} {S T W : Finset ℕ}

def aubY (r : ℕ) : ℚ := ((r:ℚ)-1)/(r+1)
def aubBoost (r : ℕ) : ℚ := (r:ℚ)/(r-1)

theorem aub_nonneg (m : T∈ascCandidates S p) (rm : r∈T) : 0≤aubY r := by
  have gt : (1:ℚ)<r := by exact_mod_cast (aub_spec m rm).2.1.one_lt
  unfold aubY
  exact div_nonneg (by linarith) (by positivity)

theorem aub_boost (m : T∈ascCandidates S p) (rm : r∈T) : 1≤aubBoost r := by
  have gt : (1:ℚ)<r := by exact_mod_cast (aub_spec m rm).2.1.one_lt
  exact (one_le_div (by linarith : (0:ℚ)<r-1)).mpr (by linarith)

theorem aub_step (m : T∈ascCandidates S p) (rm : r∈T) (qm : q∈T) (dv : q∣r+1) :
    1≤aubY r*aubBoost q := by
  obtain ⟨qb,qp,_⟩ := aub_spec m qm
  obtain ⟨rb,rp,_⟩ := aub_spec m rm
  have both := (Nat.coprime_two_left.mpr (qp.odd_of_ne_two (by omega))).mul_dvd_of_dvd_of_dvd
    (even_iff_two_dvd.mp (rp.odd_of_ne_two (by omega)).add_one) dv
  have gt : (1:ℚ)<q := by exact_mod_cast qp.one_lt
  have hi : 2*(q:ℚ)≤r+1 := by exact_mod_cast Nat.le_of_dvd (Nat.succ_pos r) both
  unfold aubY aubBoost
  rw [div_mul_div_comm,one_le_div (mul_pos (by positivity) (by linarith))]
  linarith

-- Each chosen child cancels the loss at its parent. In the boundary
-- case r+1=2q the inequality in aub_step is an equality.
theorem aub_weight (m : T∈ascCandidates S p) (sub : W⊆T) :
    (∏ r∈arn_terminals W,aubY r)≤arnRatio W := by
  let L := arn_terminals W
  let U := W \ L
  have leaves : L⊆W := filter_subset _ _
  have inside : U⊆W := sdiff_subset
  have existsChild : ∀ r∈U,∃ q∈W,q∣r+1 := by
    intro r rm
    obtain ⟨rt,abs⟩ := mem_sdiff.mp rm
    by_contra! no
    exact abs (mem_filter.mpr ⟨rt,no⟩)
  let child (r : ℕ) := if h : r∈U then (existsChild r h).choose else 0
  have spec (r : ℕ) (h : r∈U) : child r∈W ∧ child r∣r+1 := by
    simpa only [child,dif_pos h] using (existsChild r h).choose_spec
  have inj : Set.InjOn child ↑U := by
    intro r rm s sm eq
    have a := spec r rm
    have b := spec s sm
    rw [←eq] at b
    exact aub_unique m (sub (inside rm)) (sub (inside sm)) (sub a.1) a.2 b.2
  have cover : U.image child⊆W := by
    intro q qm
    obtain ⟨r,rm,rfl⟩ := mem_image.mp qm
    exact (spec r rm).1
  have boost : (∏ r∈U,aubBoost (child r))≤∏ q∈W,aubBoost q := by
    rw [←prod_image inj]
    exact prod_le_prod_of_subset_of_one_le cover
      (fun _ h => zero_le_one.trans (aub_boost m (sub (cover h))))
      (fun _ h _ => aub_boost m (sub h))
  have pair : 1≤(∏ r∈U,aubY r)*(∏ q∈W,aubBoost q) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left boost
      (prod_nonneg (fun _ h => aub_nonneg m (sub (inside h)))))
    rw [←prod_mul_distrib]
    exact one_le_prod (fun _ h =>
      aub_step m (sub (inside h)) (sub (spec _ h).1) (spec _ h).2)
  have split : (∏ r∈U,aubY r)*(∏ r∈L,aubY r)=∏ r∈W,aubY r := prod_sdiff leaves
  calc
    (∏ r∈L,aubY r) ≤ ((∏ r∈U,aubY r)*(∏ q∈W,aubBoost q))*(∏ r∈L,aubY r) :=
      le_mul_of_one_le_left (prod_nonneg fun _ h => aub_nonneg m (sub (leaves h))) pair
    _ = (∏ r∈W,aubY r)*(∏ q∈W,aubBoost q) := by rw [mul_right_comm,split]
    _ = arnRatio W := by
      rw [←prod_mul_distrib]
      apply prod_congr rfl
      intro r rm
      have gt : (1:ℚ)<r := by exact_mod_cast (aub_spec m (sub rm)).2.1.one_lt
      unfold aubY aubBoost
      rw [div_mul_div_comm,mul_comm ((r:ℚ)-1),mul_div_mul_right _ _ (sub_ne_zero.mpr gt.ne')]

theorem aub_deficit (m : T∈ascCandidates S p) {L : Finset ℕ} (sub : L⊆T) :
    1-2*(∑ r∈L,(1:ℚ)/(r+1))≤∏ r∈L,aubY r := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert r L ne ih =>
    have inside := (insert_subset_iff.mp sub).2
    have prior := ih inside
    have bound : (∏ q∈L,aubY q)≤1 := by
      apply prod_le_one (fun _ h => aub_nonneg m (inside h))
      intro q _
      unfold aubY
      exact (div_le_one (by positivity)).mpr (by linarith)
    have eq : aubY r=1-2*((1:ℚ)/(r+1)) := by unfold aubY;field_simp;ring
    have step := mul_le_mul_of_nonneg_left bound (by positivity : 0≤2*((1:ℚ)/(r+1)))
    rw [sum_insert ne,prod_insert ne,eq]
    linarith

#print axioms aub_nonneg
#print axioms aub_boost
#print axioms aub_step
#print axioms aub_weight
#print axioms aub_deficit

end FiveSeedForest
