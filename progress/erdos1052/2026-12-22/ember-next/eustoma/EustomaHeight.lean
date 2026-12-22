import EustomaScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {R : ℤ}

theorem eust_exclude (bad : PoppyBad e d) (upper : e<2*bayWidth d)
    (ev : bayWidth d%2=0) (res : (2:ℤ)^(e/2) ≡ R [ZMOD e])
    (time : 2*t=2*bayWidth d-e+1) (le : L≤2^t) (lp : 0<L)
    (room : 2*bayWidth d-e+n≤Nat.log 2 e)
    (calcM : L^2+2*(L*M+1)^2≤16*L^2*2^n) :
    (M:ℤ) < |R| := by
  by_contra! sm
  let u := 2*bayWidth d-e
  have main := eust_limit bad upper ev res
  change (16:ℤ)*e<2^u+(1-2^((u+1)/2)*R)^2 at main
  rw [show (u+1)/2=t by unfold u;omega] at main
  have lim := eust_scale time le sm
  have big := (quill_facts bad).2.2.1
  have size : 2^u*2^n≤e := by
    rw [←pow_add]
    exact (Nat.pow_le_pow_right (by decide) room).trans (Nat.pow_log_le_self 2 (by omega))
  have num : 2^u*(L^2+2*(L*M+1)^2)≤L^2*(16*e) := by
    calc
      _ ≤ 2^u*(16*L^2*2^n) := Nat.mul_le_mul_left _ calcM
      _ = L^2*(16*(2^u*2^n)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ size)
  exact (mul_lt_mul_of_pos_left main (by positivity : (0:ℤ)<(L:ℤ)^2)).not_ge
    (lim.trans (by exact_mod_cast num))

theorem eust_interval (bad : PoppyBad e d) (upper : e<2*bayWidth d)
    (ev : bayWidth d%2=0) (res : (2:ℤ)^(e/2) ≡ R [ZMOD e]) :
    23170 < |R| ∧ (e%4=3 → 92681 < |R|) := by
  let t := (2*bayWidth d-e+1)/2
  obtain ⟨_,A⟩ := elder_data bad upper
  have time : 2*t=2*bayWidth d-e+1 := A.time
  rcases eust_gap bad upper ev with ⟨one,pos,room⟩|⟨three,pos,room⟩
  · have le : 4≤2^t := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤t by omega)
    have hit := eust_exclude bad upper ev res time le (by decide) room (M:=23170) (by decide)
    exact ⟨hit,by omega⟩
  have le : 2≤2^t := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤t by omega)
  have hit := eust_exclude bad upper ev res time le (by decide) room (M:=92681) (by decide)
  norm_num at hit
  exact ⟨by omega,fun _ => hit⟩

open FiveNoFive FiveSuccessorCatalog

theorem eust_height_even {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (upper : padicValNat 2 n<2*bayWidth d) (ev : bayWidth d%2=0)
    (res : (2:ℤ)^(padicValNat 2 n/2) ≡ R [ZMOD padicValNat 2 n])
    (small : |R|≤23170 ∨ (padicValNat 2 n%4=3 ∧ |R|≤92681)) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! fail
  have := eust_interval ⟨n,S,D,free,rfl,fail⟩ upper ev res
  omega

#print axioms eust_exclude
#print axioms eust_interval
#print axioms eust_height_even

end FiveSeedForest
