import WallflowerLast

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem wall_limit (H : Verbena e d u k z n X) (big : 65536≤e) : 42≤k := by
  by_contra! small
  have low := H.low
  have ev := H.even
  apply wall_sound H big
  have cases : k=8 ∨ k=10 ∨ k=12 ∨ k=14 ∨ k=16 ∨ k=18 ∨ k=20 ∨ k=22 ∨ k=24 ∨ k=26 ∨ k=28 ∨ k=30 ∨ k=32 ∨ k=34 ∨ k=36 ∨ k=38 ∨ k=40 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact wall_eight
  · exact wall_check_10
  · exact wall_check_12
  · exact wall_check_14
  · exact wall_check_16
  · exact wall_check_18
  · exact wall_check_20
  · exact wall_check_22
  · exact wall_check_24
  · exact wall_check_26
  · exact wall_check_28
  · exact wall_check_30
  · exact wall_check_32
  · exact wall_check_34
  · exact wall_check_36
  · exact wall_check_38
  · exact wall_check_40

theorem wall_width (bad : PoppyBad e d) (side : 2*bayWidth d≤e)
    (ap : 0<A) (size : A≤2^p) (res : d ≡ A [MOD 2^w] ∨ 2^w∣d+A) :
    let j := bayWidth d
    let h := bayHeight d
    let u := e-2*j
    let g := e+4-4*h
    u<2*w → w≤u → 4*p+g≤u → 42≤p ∧ 121*2^35<A ∧ 181≤u := by
  intro j h u g lo hi cap
  obtain ⟨k,n,X,kp,top,H⟩ := verbena_result bad side ap size res lo hi cap
  have lk := wall_limit H (quill_facts bad).2.2.1
  have bd := Nat.pow_le_pow_right (by decide : 0<2) lk
  have time : 4*k+13≤u := H.time
  norm_num at bd ⊢
  omega

#print axioms wall_limit
#print axioms wall_width

end FiveSeedForest
