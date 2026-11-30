import FiveBinaryRemove43
import FiveBinaryIsolatedEleven
namespace FiveSeedForest
open FiveNoFive Finset
set_option maxHeartbeats 2600000

/-- The one-payment component containing 43, but neither 7 nor 31, is
precisely the component at divisor 7. -/
theorem exclusive_43_index {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (ids : d∣padicValNat 2 n) (gt : 1<d) (cheap : oddCost S (blockForest n S d)≤1)
    (hit : 43∈blockForest n S d) (no7 : 7∉blockForest n S d) (no31 : 31∉blockForest n S d) :
    d=7 := by
  classical
  by_contra ne
  have no : ¬7∣d := by
    intro seven
    have ix:=seven.trans ids
    have own : 43∈blockForest n S 7 := by rw [seventh_component D ix];exact mem_singleton_self _
    exact disjoint_left.mp (block_forests_disjoint D ids ix ne) hit own
  let T:=blockForest n S d
  let R:=T.erase 43
  obtain ⟨price,prod,coarse,fine⟩:=erase_43_weights D ids gt cheap hit no7 no31
  change abundance T=44/43*abundance R at prod
  have rp : 0<abundance R := prod_pos (fun r _ => by positivity)
  have convert_bound (K : ℚ) (b : 1-1/abundance R≤K) : (1-K)*abundance R≤1 := by
    apply (le_div_iff₀ rp).mp
    linarith
  have upper : abundance T≤11/10 := by
    have h:=convert_bound _ coarse
    linarith
  obtain ⟨low,high⟩:=price_eleven_window D ids gt no price upper
  change 33/32*signedTail≤abundance T at low
  change abundance T≤(33/32)/signedTail at high
  by_cases inc : 127∈T
  · have kept : 127∈R:=mem_erase.mpr ⟨by decide,inc⟩
    have bound : (128/127:ℚ)≤abundance R := by
      have h:=mul_prod_erase R (fun r : ℕ => (1:ℚ)+1/r) kept
      have rest : (1:ℚ)≤∏r∈R.erase 127,(1+1/(r:ℚ)) :=
        one_le_prod (fun r _ => le_add_of_nonneg_right (by positivity))
      rw [show (1:ℚ)+1/(127:ℕ)=128/127 by norm_num] at h
      change (128/127:ℚ)≤∏r∈R,(1+1/(r:ℚ))
      rw [←h]
      exact le_mul_of_one_le_right (by norm_num) rest
    dsimp [signedTail] at high
    linarith
  · have bound:=convert_bound _ (fine inc)
    dsimp [signedTail] at low
    linarith

theorem single_cost_index_or_small_prime {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (ids : d∣padicValNat 2 n) (gt : 1<d) (cheap : oddCost S (blockForest n S d)≤1) :
    d=7 ∨ 7∈blockForest n S d ∨ 31∈blockForest n S d := by
  classical
  by_cases seven : 7∈blockForest n S d
  · exact Or.inr (Or.inl seven)
  by_cases thirty : 31∈blockForest n S d
  · exact Or.inr (Or.inr thirty)
  obtain ⟨r,leaf,h⟩:=three_single_terminals D ids gt cheap
  have rm:=(mem_filter.mp leaf).1
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · exact False.elim (seven rm)
  · exact False.elim (thirty rm)
  · exact Or.inl (exclusive_43_index D ids gt cheap rm seven thirty)
end FiveSeedForest
#print axioms FiveSeedForest.exclusive_43_index
#print axioms FiveSeedForest.single_cost_index_or_small_prime
