import UlexForest
import PeonyHeight
import MagnoliaBand
import IvyCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def violetRead (k x : ℕ) :=
  if h : ∃q : ℕ,q<2^k ∧ (x+1)*q ≡ 1 [MOD 2^k] then Classical.choose h else 0

theorem violet_read_small (k x : ℕ) : violetRead k x<2^k := by
  unfold violetRead
  split
  · next h => exact (Classical.choose_spec h).1
  positivity

theorem violet_read (big : 1<f) (odd : Odd f)
    (small : q<2^k) (hit : f*q ≡ 1 [MOD 2^k]) :
    violetRead k ((f-1)%2^k)=q := by
  have word : (f-1)%2^k+1 ≡ f [MOD 2^k] := by
    simpa only [Nat.sub_add_cancel big.le] using (Nat.mod_modEq (f-1) (2^k)).add_right 1
  have ok : ∃y : ℕ, y<2^k ∧ ((f-1)%2^k+1)*y ≡ 1 [MOD 2^k] :=
    ⟨q,small,(word.mul_right q).trans hit⟩
  unfold violetRead
  rw [dif_pos ok]
  obtain ⟨low,eq⟩ := Classical.choose_spec ok
  have same := (word.symm.mul_right _).trans (eq.trans hit.symm)
  exact (Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_right.mpr odd).pow_right k).symm
    same).eq_of_lt_of_lt low small

noncomputable def violetSet : ℕ → Finset ℕ
  | 0 => (ivyBase 0).image (violetRead 0)
  | n+1 => violetSet n ∪ (ivyBase (n+1)).image (violetRead (n+1))

theorem violet_set_mem (le : k≤t) (legal : Ivy (f-1)) (big : 1<f) (odd : Odd f)
    (small : q<2^k) (hit : f*q ≡ 1 [MOD 2^k]) : q∈violetSet t := by
  have at_k : q∈(ivyBase k).image (violetRead k) :=
    mem_image.mpr ⟨_,ivy_base legal k,violet_read big odd small hit⟩
  induction t,le using Nat.le_induction with
  | base =>
    cases k with
    | zero => exact at_k
    | succ k => rw [violetSet];exact mem_union_right _ at_k
  | succ t _ ih => rw [violetSet];exact mem_union_left _ ih

theorem violet_set_small (hit : q∈violetSet t) : q<2^t := by
  induction t with
  | zero =>
    obtain ⟨x,_,rfl⟩ := mem_image.mp hit
    exact violet_read_small _ _
  | succ t ih =>
    rw [violetSet] at hit
    rcases mem_union.mp hit with l|r
    · exact (ih l).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨x,_,rfl⟩ := mem_image.mp r
    exact violet_read_small _ _

#print axioms violet_read_small
#print axioms violet_read
#print axioms violet_set_mem
#print axioms violet_set_small

end FiveSeedForest
