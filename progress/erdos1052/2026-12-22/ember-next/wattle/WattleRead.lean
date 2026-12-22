import WattleCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def wattleAll (k : ℕ) := (range 6).biUnion fun r => wattleWords r k

theorem wattle_all_mem (H : WattlePath p) (k : ℕ) :
    (p-1)%2^k∈wattleAll k := by
  exact mem_biUnion.mpr ⟨_,mem_range.mpr (by have := wattle_state H;omega : p%7<6),
    wattle_mem H k⟩

theorem wattle_all_count (k : ℕ) : 89^k*(wattleAll k).card≤60*117^k := by
  have sum : ∑r∈range 6,wattleWeight r=960 := by decide
  have bd := sum_le_sum (s:=range 6) (fun r _ => wattle_count k r)
  rw [←Finset.mul_sum,←Finset.sum_mul,sum] at bd
  unfold wattleAll
  apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
  rw [mul_assoc] at bd
  omega

noncomputable def wattleSet : ℕ → Finset ℕ
  | 0 => (wattleAll 0).image (violetRead 0)
  | n+1 => wattleSet n ∪ (wattleAll (n+1)).image (violetRead (n+1))

theorem wattle_set_mem (le : k≤t) (legal : WattlePath f) (big : 1<f) (odd : Odd f)
    (small : q<2^k) (hit : f*q ≡ 1 [MOD 2^k]) : q∈wattleSet t := by
  have at_k : q∈(wattleAll k).image (violetRead k) :=
    mem_image.mpr ⟨_,wattle_all_mem legal k,violet_read big odd small hit⟩
  induction t,le using Nat.le_induction with
  | base =>
    cases k with
    | zero => exact at_k
    | succ k => rw [wattleSet];exact mem_union_right _ at_k
  | succ t _ ih => rw [wattleSet];exact mem_union_left _ ih

theorem wattle_set_small (hit : q∈wattleSet t) : q<2^t := by
  induction t with
  | zero =>
    obtain ⟨x,_,rfl⟩ := mem_image.mp hit
    exact violet_read_small _ _
  | succ t ih =>
    rw [wattleSet] at hit
    rcases mem_union.mp hit with l|r
    · exact (ih l).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨x,_,rfl⟩ := mem_image.mp r
    exact violet_read_small _ _

theorem wattle_total (t : ℕ) : 89^t*(wattleSet t).card≤256*117^t := by
  induction t with
  | zero =>
    rw [wattleSet]
    exact (Nat.mul_le_mul_left _ card_image_le).trans ((wattle_all_count 0).trans (by decide))
  | succ t ih =>
    have le : (wattleSet (t+1)).card≤(wattleSet t).card+(wattleAll (t+1)).card := by
      rw [wattleSet]
      exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    apply (Nat.mul_le_mul_left _ le).trans
    rw [mul_add]
    apply (Nat.add_le_add_left (wattle_all_count (t+1)) _).trans
    rw [pow_succ,pow_succ,mul_right_comm]
    omega

#print axioms wattle_all_mem
#print axioms wattle_all_count
#print axioms wattle_set_mem
#print axioms wattle_set_small
#print axioms wattle_total

end FiveSeedForest
