import LantanaBalance

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem lantana_frame (H : KalmiaSide e d j h u q C)
    (scale : 2*k+4*h=e+u)
    (legal : Ivy (d-1)) (res : d%8=1)
    (near : (2^j-d)*2^h≤2*2^j)
    (span : u+r≤s) (room : 3*s<j-h) (deep : s<h)
    (lim : 2*q+1<2^s) (rr : 7≤r) :
    LantanaBand d j (j-h) (2^j-d) k q ∧ C≤2^(j-h) ∧
    ∃ M, 0<M ∧ M*(2^(j-h))^2=2^j*2^k ∧
      2^j*q=M*(2^j-d)^2+(C+q*(2^j-d)) := by
  obtain ⟨pos,cap,_⟩ := kalmia_limit H
  obtain ⟨cp,high,hj,lt,low,M,mp,ax,eq⟩ := lantana_balance H scale
  have tight := fern_strict high hj lt res near
  rw [pow_succ'] at tight
  have cle := cap.trans (Nat.pow_le_pow_right (by decide : 0<2) (show u≤j-h by omega))
  have err : C+q*(2^j-d)<2^j := by
    have b : 2*q+1<2^h := lim.trans_le (Nat.pow_le_pow_right (by decide) deep.le)
    have left : C+q*(2^j-d)≤(2*q+1)*2^(j-h) := by
      nlinarith only [cle,Nat.mul_le_mul_left q tight.le]
    have right := Nat.mul_lt_mul_of_pos_right b (show 0<2^(j-h) by positivity)
    rw [←pow_add,Nat.add_sub_of_le hj] at right
    exact left.trans_lt right
  obtain ⟨left,right⟩ := lantana_scale (by positivity) cp ax eq err
  exact ⟨⟨legal,pos,Nat.add_sub_of_le lt.le,by omega,by omega,low,tight,left,right⟩,
    cle,M,mp,ax,eq⟩

theorem lantana_tiny (lim : 2*q+1<2^s) (room : 3*s<a) (le : v≤s) (le' : b≤s) :
    (2*q+1)*2^v<2^(a-b) := by
  apply (Nat.mul_lt_mul_of_pos_right lim (by positivity : 0<2^v)).trans_le
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms lantana_frame
#print axioms lantana_tiny

end FiveSeedForest
