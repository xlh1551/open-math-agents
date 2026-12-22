import EdelCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def edelAll (k : ℕ) := (range 1001).biUnion fun r => edelWords r k

theorem edel_all_mem (H : EdelPath p) (k : ℕ) :
    (p-1)%2^k∈edelAll k := by
  exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.mod_lt _ (by decide : 0<1001)),
    edel_mem H k⟩

theorem edel_all_count (k : ℕ) : 13^k*(edelAll k).card≤265707*16^k := by
  have sum := (edel_sum 1001).trans edel_total_weight
  have bd := sum_le_sum (s:=range 1001) (fun r hr => edel_count k r (mem_range.mp hr))
  rw [←Finset.mul_sum,←Finset.sum_mul,sum] at bd
  unfold edelAll
  apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
  exact bd

noncomputable def edelSet : ℕ → Finset ℕ
  | 0 => (edelAll 0).image (violetRead 0)
  | n+1 => edelSet n ∪ (edelAll (n+1)).image (violetRead (n+1))

theorem edel_set_mem (le : k≤t) (legal : EdelPath f) (big : 1<f) (odd : Odd f)
    (small : q<2^k) (hit : f*q ≡ 1 [MOD 2^k]) : q∈edelSet t := by
  have at_k : q∈(edelAll k).image (violetRead k) :=
    mem_image.mpr ⟨_,edel_all_mem legal k,violet_read big odd small hit⟩
  induction t,le using Nat.le_induction with
  | base =>
    cases k with
    | zero => exact at_k
    | succ k => rw [edelSet];exact mem_union_right _ at_k
  | succ t _ ih => rw [edelSet];exact mem_union_left _ ih

theorem edel_set_small (hit : q∈edelSet t) : q<2^t := by
  induction t with
  | zero =>
    obtain ⟨x,_,rfl⟩ := mem_image.mp hit
    exact violet_read_small _ _
  | succ t ih =>
    rw [edelSet] at hit
    rcases mem_union.mp hit with l|r
    · exact (ih l).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨x,_,rfl⟩ := mem_image.mp r
    exact violet_read_small _ _

theorem edel_total (t : ℕ) : 13^t*(edelSet t).card≤1417104*16^t := by
  induction t with
  | zero =>
    rw [edelSet]
    exact (Nat.mul_le_mul_left _ card_image_le).trans ((edel_all_count 0).trans (by decide))
  | succ t ih =>
    have le : (edelSet (t+1)).card≤(edelSet t).card+(edelAll (t+1)).card := by
      rw [edelSet]
      exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    apply (Nat.mul_le_mul_left _ le).trans
    rw [mul_add]
    apply (Nat.add_le_add_left (edel_all_count (t+1)) _).trans
    rw [pow_succ,pow_succ,mul_right_comm]
    omega

#print axioms edel_all_mem
#print axioms edel_all_count
#print axioms edel_set_mem
#print axioms edel_set_small
#print axioms edel_total

end FiveSeedForest
