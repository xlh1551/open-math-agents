import AstrantiaRestrict

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {r : ℕ} {T V : Finset ℕ}

-- The weighting proof of ArnicaLeaves now uses only the local divisibility.
theorem ast_weights (free : AstFree V) (sub : T⊆V) :
    (∑r∈T,arn_weight r)≤2*∑r∈arn_terminals T,arn_weight r := by
  classical
  let L:=arn_terminals T
  let U:=T\L
  have leaves : L⊆T := filter_subset _ _
  have existsChild : ∀r∈U,∃q∈T,q∣r+1 := by
    intro r rm
    obtain ⟨rt,abs⟩:=mem_sdiff.mp rm
    by_contra! no
    exact abs (mem_filter.mpr ⟨rt,no⟩)
  let child (r : ℕ) := if h : r∈U then (existsChild r h).choose else 0
  have spec (r : ℕ) (m : r∈U) : child r∈T ∧ child r∣r+1 := by
    simpa only [child,dif_pos m] using (existsChild r m).choose_spec
  have inj : Set.InjOn child ↑U := by
    intro r rm s sm eqc
    by_contra ne
    have q:=spec r rm
    have z:=spec s sm
    rw [←eqc] at z
    exact ne (ast_unique free (sub (mem_sdiff.mp rm).1) (sub (mem_sdiff.mp sm).1) (sub q.1) q.2 z.2)
  have localWeight (r : ℕ) (m : r∈U) : 2*arn_weight r≤arn_weight (child r) := by
    obtain ⟨qm,qd⟩:=spec r m
    obtain ⟨qb,qp,_⟩ := free.spec _ (sub qm)
    obtain ⟨rb,rp,_⟩ := free.spec _ (sub (mem_sdiff.mp m).1)
    have q2 : child r≠2 := by omega
    have r2 : r≠2 := by omega
    have dvd:=(Nat.coprime_two_left.mpr (qp.odd_of_ne_two q2)).mul_dvd_of_dvd_of_dvd
      (even_iff_two_dvd.mp (rp.odd_of_ne_two r2).add_one) qd
    have size:=Nat.le_of_dvd (Nat.succ_pos r) dvd
    have hq : (1:ℚ)<child r := by exact_mod_cast qp.one_lt
    have hr : (1:ℚ)<r := by exact_mod_cast rp.one_lt
    have h : 2*(child r:ℚ)≤r+1 := by exact_mod_cast size
    unfold arn_weight
    field_simp [show 0<(r:ℚ)-1 by linarith,show 0<(child r:ℚ)-1 by linarith]
    linarith
  have imageSub : U.image child⊆T := by
    intro q m
    obtain ⟨r,rm,rfl⟩:=mem_image.mp m
    exact (spec r rm).1
  have pos (r : ℕ) (m : r∈T) : 0≤arn_weight r := by
    have greater : (1:ℚ)<r := by exact_mod_cast (free.spec _ (sub m)).2.1.one_lt
    exact div_nonneg (by norm_num) (by linarith)
  have est : 2*(∑r∈U,arn_weight r)≤∑q∈T,arn_weight q := calc
    _ = ∑r∈U,2*arn_weight r := mul_sum ..
    _ ≤ ∑r∈U,arn_weight (child r) := sum_le_sum localWeight
    _ = ∑q∈U.image child,arn_weight q := (sum_image inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg imageSub (fun r m _ => pos r m)
  have split : (∑r∈U,arn_weight r)+(∑r∈L,arn_weight r)=∑r∈T,arn_weight r := sum_sdiff leaves
  change _≤2*∑r∈L,arn_weight r
  linarith

theorem ast_deficit (free : AstFree V) (sub : T⊆V) :
    1-arnRatio T≤2*∑ r∈arn_terminals T,arn_weight r :=
  (arn_deficit T (fun _ m => (free.spec _ (sub m)).2.1.one_lt)).trans (ast_weights free sub)

theorem ast_initial (free : AstFree V) : 4/7≤arnRatio V := by
  let L := arn_terminals V
  have forms : ∀ r∈L.erase 7,∃ v : ℕ,3<v ∧ Odd v ∧ r+1=2^v := by
    intro r rm
    obtain ⟨ne,m⟩ := mem_erase.mp rm
    obtain ⟨v,big,odd,rv⟩ := ast_terminal free (Finset.Subset.refl V) m (fun _ h _ => h)
    refine ⟨v,?_,odd,rv⟩
    by_contra! lt
    rw [show v=3 by omega] at rv
    omega
  have series := arn_odd_leaf_series (by decide : 3≤(3:ℕ)) ⟨1,rfl⟩ forms
  norm_num1 at series
  have loss : (∑ r∈L,arn_weight r)≤(∑ r∈L.erase 7,arn_weight r)+1/6 := by
    by_cases m : 7∈L
    · have exactSum := sum_erase_add _ arn_weight m
      rw [show arn_weight 7=1/6 by norm_num [arn_weight]] at exactSum
      exact exactSum.ge
    rw [erase_eq_of_notMem m]
    linarith
  have upper : 1-arnRatio V≤2*∑ r∈L,arn_weight r := ast_deficit free (Finset.Subset.refl V)
  linarith

theorem ast_erase (m : r∈T) :
    arnRatio T=(r:ℚ)/(r+1)*arnRatio (T.erase r) :=
  (mul_prod_erase T (fun i : ℕ => (i:ℚ)/(i+1)) m).symm

theorem ast_piece {D : Finset ℕ} (sub : D⊆T) :
    arnRatio T=arnRatio D*arnRatio (T \ D) := by
  unfold arnRatio
  rw [mul_comm,prod_sdiff sub]

theorem ast_rate {a : ℕ} (le : a≤r) : (a:ℚ)/(a+1)≤(r:ℚ)/(r+1) := by
  have h : (a:ℚ)≤r := by exact_mod_cast le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem ast_half (m : r∈T) (lo : 61≤r) (free : AstFree (T.erase r)) : 1/2<arnRatio T := by
  rw [ast_erase m]
  have h := mul_le_mul (ast_rate lo) (ast_initial free) (by norm_num) (by positivity)
  norm_num1 at h
  linarith

#print axioms ast_weights
#print axioms ast_deficit
#print axioms ast_initial
#print axioms ast_erase
#print axioms ast_piece
#print axioms ast_rate
#print axioms ast_half

end FiveSeedForest
