import VerbascumHalf

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {P : ℕ}

theorem vb_half (D : Waterlily d j h m q) (wm : m=w+2) (edge : 2*a=w+1)
    (am : A+1=2^(a+1)) (H : Urena Y X w q P M E)
    (lo : A*X≤2^a*Y) (run : 2^b*(2^a*Y-A*X)≤X) :
    b≤a := by
  have eq : (2^a)^2=2*2^w := by rw [←pow_mul,mul_comm a 2,edge,pow_succ']
  have sc : (2^a)^2*A^2=2*A^2*2^w := by rw [eq];ring
  obtain ⟨gt,lim⟩ := urena_eight H (by omega) (by decide : 0<2) le_rfl sc lo run
  have ne : 2*q ≠ A^2+1 := vb_no_one D wm edge am
  have odd : A%2=1 := by rw [pow_succ'] at am;omega
  have sq := Nat.mul_mod A A 2
  rw [odd,←pow_two] at sq
  have zp : 3≤2*q-A^2 := by
    by_contra! bad
    apply ne
    omega
  by_contra! no
  have more := Nat.pow_le_pow_right (by decide : 0<2) (by omega : w+2≤a+b)
  rw [pow_add] at more
  have := Nat.mul_le_mul more zp
  have p : 0<2^w := by positivity
  omega

theorem vb_edge (oq : q%2=1) (edge : w=2*a) (am : A+1=2^(a+1))
    (H : Urena Y X w q P M E) (lo : A*X≤2^a*Y) (run : 2^b*(2^a*Y-A*X)≤X) :
    b≤a+1 := by
  have eq : (2^a)^2=2^w := by rw [←pow_mul,mul_comm a 2,edge]
  have sc : (2^a)^2*A^2=1*A^2*2^w := by rw [eq];ring
  obtain ⟨gt,lim⟩ := urena_eight H (by omega) (by decide : 0<1) (by decide) sc lo run
  have odd : A%2=1 := by rw [pow_succ'] at am;omega
  have sq := Nat.mul_mod A A 2
  rw [odd,←pow_two] at sq
  have zp : 2≤1*q-A^2 := by omega
  by_contra! no
  have more := Nat.pow_le_pow_right (by decide : 0<2) (by omega : w+2≤a+b)
  rw [pow_add] at more
  have := Nat.mul_le_mul more zp
  have p : 0<2^w := by positivity
  omega

#print axioms vb_half
#print axioms vb_edge

end FiveSeedForest
