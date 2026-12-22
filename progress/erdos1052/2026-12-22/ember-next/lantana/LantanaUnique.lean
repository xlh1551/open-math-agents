import LantanaLow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem lantana_root (H : NettleUpper e d f a j h q)
    (shape : q=2^(j-a)+(1+2^v*x)) (pos : 1≤v)
    (room : v+v≤j) (depth : v≤j-a) :
    d ≡ 1+2^v*x [MOD 2^(v+v)] := by
  let Z := 1+2^v*x
  have ox : Z%2=1 := by
    have : 2∣2^v*x := dvd_mul_of_dvd_left (pow_dvd_pow 2 pos) _
    unfold Z
    omega
  have rel : Z*q=Z^2+2^(j-a)+2^(j-a+v)*x := by
    unfold Z
    rw [shape,pow_add]
    ring
  have dv := pow_dvd_pow 2 (show v+v≤j-a+v by omega)
  have other : Z^2+2^(j-a) ≡ Z*q [MOD 2^(v+v)] := by
    rw [rel]
    simpa only [add_zero] using ((Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left dv x)).add_left (Z^2+2^(j-a))).symm
  exact nettle_unique H.small H.odd H.oq ox (H.main.of_dvd (pow_dvd_pow 2 room)) other

theorem lantana_upper (H : NettleUpper e d f a j h q) (legal : Ivy (d-1))
    (shape : q=2^(j-a)+(2^v-1)^2) (start : 2≤v)
    (room : v+1+(v+1)≤j) (depth : v+1≤j-a) : (v-1)%4=0 := by
  have id : (2^v-1)^2=1+2^(v+1)*(2^(v-1)-1) := by
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show 1≤v by omega)
    rw [show v=l+1 by omega]
    rw [Nat.add_sub_cancel,pow_succ 2 (l+1),pow_succ 2 l]
    have p := Nat.sub_add_cancel (show 1≤2^l from (show 0<2^l by positivity))
    have t := Nat.sub_add_cancel (show 1≤2^l*2 by omega)
    nlinarith only [t,congrArg (· ^ 2) t,congrArg ((2^l*2*2)*·) p]
  rw [id] at shape
  have r := lantana_root H shape (by omega) room depth
  apply lantana_low legal _ (by omega)
  rwa [show v-1+2=v+1 by omega]

#print axioms lantana_root
#print axioms lantana_upper

end FiveSeedForest
