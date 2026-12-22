import BorageShift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W J K Q S Z : ℕ}

theorem borage_s (H : Aconite D Y p w u v t n z) :
    ∃ S, Ivy S ∧ S=t+2^(v-1)*t^2+2^(w-v)*(2*Y) := by
  have vp := H.vp
  have vw := (borage_order H).le.trans H.le
  have val := H.form
  have id := H.next
  let S := t+2^(v-1)*t^2+2^(w-v)*(2*Y)
  have eq : p=2^v*(2*S) := by
    apply Nat.add_right_cancel (show _ + 1 = _ + 1 from ?_)
    rw [id,val,show 2^w=2^v*2^(w-v) by rw [←pow_add,Nat.add_sub_of_le vw]]
    unfold S
    rw [show 2^v=2*2^(v-1) by rw [←pow_succ',Nat.sub_add_cancel (by omega)]]
    ring
  exact ⟨S,lantana_cut H.ip (i:=v) (by rw [eq,Nat.mul_div_cancel_left _ (by positivity)]),rfl⟩

theorem borage_s_low (H : Aconite D Y p w u v t n z) :
    ∃ S, Ivy S ∧ S ≡ t+2^(v-1) [MOD 2^v] := by
  obtain ⟨S,leg,eq⟩ := borage_s H
  have vp := H.vp
  have room := H.room
  have size := H.size
  have tail := H.tail
  have ot : t^2%2=1 := by rw [sq,Nat.mul_mod,show t%2=1 by omega]
  have md := borage_low (k:=v-1) ot
  rw [Nat.sub_add_cancel (by omega : 1≤v)] at md
  have drop := dvd_mul_of_dvd_left (pow_dvd_pow 2 (show v≤w-v by omega)) (2*Y)
  refine ⟨S,leg,?_⟩
  rw [eq]
  simpa using (md.add_left t).add drop.modEq_zero_nat

#print axioms borage_s
#print axioms borage_s_low

end FiveSeedForest
