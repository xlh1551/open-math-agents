import BouvardiaMark

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n t f a b F q r z : ℕ} {S T : Finset ℕ}

-- A near-dyadic quotient with positive cost must either pay a second
-- time or contain at least one of the two marked vertices.
theorem bov_double {e : ℕ} (D : Data n S) (clean : ∀ s∈insert 2 S,¬s∣F)
    (cap : F*shiftProduct (forest (ordinary n S) F)∣2*n) (no : ¬3∣F)
    (low : 8191*2^e≤8192*F) (high : 8192*F≤8193*2^e)
    (paid : 0<oddCost S (forest (ordinary n S) F)) :
    let W := forest (ordinary n S) F
    2≤oddCost S W+bovMark W := by
  intro W
  change 0<oddCost S W at paid
  by_contra! small
  have cheap : oddCost S W=1 := by omega
  have zero : (W∩{7,31}).card=0 := by change bovMark W=0;omega
  have empty := card_eq_zero.mp zero
  have no7 : 7∉W := fun h => notMem_empty 7
    (empty ▸ (show 7∈W∩{7,31} from mem_inter.mpr ⟨h,by decide⟩))
  have no31 : 31∉W := fun h => notMem_empty 31
    (empty ▸ (show 31∈W∩{7,31} from mem_inter.mpr ⟨h,by decide⟩))
  obtain ⟨z,zm,r,rm,dv,price⟩ := bov_price D cheap
  have pos : 0<F := by
    have : 0<(2:ℕ)^e := by positivity
    omega
  have zp := ((D.repeated z).mp zm).1
  have balance : F*shiftProduct W=ascPay S W*(∏ q∈W,q) := arn_balance D pos clean cap
  rw [price] at balance
  obtain ⟨first,more⟩ := bov_floor D (show W⊆ordinary n S from filter_subset _ _)
    (arn_no_three D no) no7 no31 balance cheap zm rm dv
  have mem : z∈({11,17,19,41,53,79} : Finset ℕ) := by
    rcases D.shape with h|h <;> rw [h] at zm <;>
      simp only [mem_insert,mem_singleton] at zm ⊢ <;> omega
  exact bov_exclude mem low high (bov_ratio D pos clean cap price zp.pos)
    (arn_upper W) first more

theorem bov_gap {e G : ℕ} (D : Data n S) (clean : ∀ s∈insert 2 S,¬s∣G)
    (cap : (F*G)*shiftProduct (forest (ordinary n S) (F*G))∣2*n) (cop : F.Coprime G)
    (no : ¬3∣G) (low : 8191*2^e≤8192*G) (high : 8192*G≤8193*2^e)
    (paid : oddCost S (forest (ordinary n S) F)<oddCost S (forest (ordinary n S) (F*G))) :
    let W := forest (ordinary n S) F
    let V := forest (ordinary n S) (F*G)
    oddCost S W+bovMark W+2≤oddCost S V+bovMark V := by
  dsimp only
  rw [arn_sum D cap cop] at paid ⊢
  rw [bov_add D cap cop]
  have two : 2≤oddCost S (forest (ordinary n S) G)+bovMark (forest (ordinary n S) G) :=
    bov_double D clean (arn_cap cap (dvd_mul_left _ _)) no low high (by omega)
  omega

#print axioms bov_double
#print axioms bov_gap

end FiveSeedForest
