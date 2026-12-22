import BorageIndex

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem borage_ordinary (H : Aconite D Y p w u v t n z)
    (shape : t+1=2^k*c) (co : c%2=1) (small : k<v-1) (kr : k%4=0) : False := by
  have vu := borage_order H
  have vp := H.vp
  have ou := H.odd
  have vr := H.vr
  have link := borage_link H shape co (by omega)
  have lt : v+k<u := by omega
  obtain ⟨kp,kn⟩ := borage_k H shape co
  have un := aconite_width H
  have size := H.size
  have room := H.room
  have length : u+v+k+4≤w := by omega
  have hd := (pow_dvd_pow 2 length).trans H.high
  exact zizia_first_cut H.legal H.iy vp (by omega) lt vr kr ou co shape hd
    (borage_expand H length (by omega))

theorem borage_resonance (H : Aconite D Y p w u v t n z) :
    u=2*v-1 ∧ ∃ a, t+1=2^(v-1)+2^v*a := by
  obtain ⟨k,c,odd,shape⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : t+1≠0)
  have co := Nat.odd_iff.mp odd
  rcases borage_index H shape co with eq|⟨small,kr⟩
  · have vp := H.vp
    have vr := H.vr
    have ou := H.odd
    have vu := borage_order H
    have ku : k=u-v := by
      by_contra ne
      have := borage_link H shape co ne
      omega
    refine ⟨by omega,c/2,?_⟩
    rw [shape,eq,show 2^v=2^(v-1)*2 by rw [←pow_succ,Nat.sub_add_cancel (by omega)]]
    have dc := congrArg (2^(v-1)*·) (show c=1+2*(c/2) by omega)
    rw [mul_add,mul_one,←mul_assoc] at dc
    exact dc
  exact False.elim (borage_ordinary H shape co small kr)

#print axioms borage_ordinary
#print axioms borage_resonance

end FiveSeedForest
