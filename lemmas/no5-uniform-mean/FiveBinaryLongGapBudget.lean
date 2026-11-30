import FiveBinaryDistantWindow
import FiveBinarySingleComponentCount
namespace FiveSeedForest
open FiveNoFive Finset
set_option maxHeartbeats 2400000

theorem no_index_below_1777 {n d p : ℕ} {S : Finset ℕ} (D : Data n S)
    (ids : d∣padicValNat 2 n) (pp : p.Prime) (pd : p∣d) (low : p<1777) : p=7 := by
  rcases middle_prime_index D pp (pd.trans ids) (by omega) with eq|eq <;> omega

theorem initial_gap_price {n d N B : ℕ} {S : Finset ℕ} (D : Data n S)
    (ids : d∣padicValNat 2 n) (gt : 1<d) (gap : ∀p,p.Prime → p∣d → p<N → p=7)
    (bp : 0<B) (far : 64*(129*B)≤2^N) (cap : oddPrice S (blockForest n S d)≤B) :
    1+1/(10*((129*B:ℕ):ℚ))≤abundance (blockForest n S d) :=
  price_window_premium D ids gt (by decide) (distant_price_window D ids gap bp far) cap

theorem far_price_count {n N B : ℕ} {S J : Finset ℕ} (D : Data n S)
    (ids : ∀d∈J,d∣padicValNat 2 n) (gt : ∀d∈J,1<d)
    (gap : ∀d∈J,∀p,p.Prime → p∣d → p<N → p=7)
    (bp : 0<B) (far : 64*(129*B)≤2^N) (cap : ∀d∈J,oddPrice S (blockForest n S d)≤B) :
    J.card<645*B := by
  let M:=129*B
  have mp : (0:ℚ)<M:=by have h : 0<M:=Nat.mul_pos (by decide) bp;exact_mod_cast h
  have weight : (1+1/(10*(M:ℚ)))^J.card≤∏d∈J,abundance (blockForest n S d) := by
    rw [←prod_const]
    apply prod_le_prod (fun _ _ => by positivity)
    exact fun d dm => initial_gap_price D (ids d dm) (gt d dm) (gap d dm) bp far (cap d dm)
  have bound:=weight.trans_lt (proper_forest_product D ids gt)
  have bern (m : ℕ) : 1+(m:ℚ)*(1/(10*(M:ℚ)))≤(1+1/(10*(M:ℚ)))^m := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ,Nat.cast_succ]
      have step:=mul_le_mul_of_nonneg_right ih (show 0≤1+1/(10*(M:ℚ)) by positivity)
      nlinarith only [step,show 0≤(m:ℚ)*(1/(10*(M:ℚ)))^2 by positivity]
  have rat:=(bern J.card).trans_lt bound
  have m : (J.card:ℚ)<5*M := by field_simp [mp.ne'] at rat;linarith
  change (J.card:ℚ)<5*((129*B:ℕ):ℚ) at m
  push_cast at m
  exact_mod_cast (show (J.card:ℚ)<645*B by linarith)

theorem cost_count_279 {n e : ℕ} {S : Finset ℕ} (D : Data n S) (limit : e≤279) :
    (costLayer n S e).card<645*79^e := by
  apply far_price_count (N:=1777) D (fun d dm => (layer_spec dm).1) (fun d dm => (layer_spec dm).2.1)
    (fun d dm p => no_index_below_1777 D (layer_spec dm).1) (by positivity)
  · exact (Nat.mul_le_mul_left 64 (Nat.mul_le_mul_left 129 (Nat.pow_le_pow_right (by decide) limit))).trans (by decide +kernel)
  · intro d dm
    obtain ⟨ids,gt,cheap⟩:=layer_spec dm
    exact (price_facts D ids gt).2.1.trans (Nat.pow_le_pow_right (by decide) cheap)

theorem multiplicity_280 {n : ℕ} {S : Finset ℕ} (D : Data n S) :
    280*((padicValNat 2 n).divisors.card-1) ≤
      (∑s∈S,n.factorization s) + 645*∑i∈range 280,79^i := by
  have b:=layer_budget (k:=280) D
  rw [mul_sum]
  exact b.trans (Nat.add_le_add_left (sum_le_sum (fun i im => (cost_count_279 D (by have x:=mem_range.mp im;omega)).le)) _)
end FiveSeedForest
#print axioms FiveSeedForest.initial_gap_price
#print axioms FiveSeedForest.cost_count_279
#print axioms FiveSeedForest.multiplicity_280
