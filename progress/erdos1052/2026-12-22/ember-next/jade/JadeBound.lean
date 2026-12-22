import JadeMinus

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem jade_bound (H : PeonyLower e d j h u q) (ep : e.Prime) (odd : Odd e)
    (large : 65536≤e) (cap : 2*q≤2^u) (old : e≤4*2^u+q+4)
    (dv : 120*e∣d-1) (oh : Odd h) (gp : 3≤e+4-4*h) (res : (e+4-4*h)%3≠2) :
    96*e≤17*2^u ∧ (e+1≠4*h → 6*e<2^u) ∧
    (e%8=1 → 90*e<2^u) ∧ (e%8=5 → 10*e<2^u) ∧ (e%8=7 → 14*e<2^u) := by
  have ho := Nat.odd_iff.mp oh
  rcases jade_sign ep odd with ⟨c,s⟩|⟨c,s⟩
  · obtain ⟨k,_,bound,hk⟩ := jade_plus H ep odd large cap old dv c s
    rcases hk with ⟨r,m⟩|⟨r,m,p⟩
    · have := Nat.mul_le_mul_left e (show 90≤k by omega)
      omega
    have := Nat.mul_le_mul_left e (show 14≤k by omega)
    omega
  obtain ⟨k,_,bound,gain,hk⟩ := jade_minus H ep odd large cap old dv c s
  rcases hk with ⟨r,m⟩|⟨r,m⟩
  · have := Nat.mul_le_mul_left e (show 6≤k by omega)
    omega
  have := Nat.mul_le_mul_left e (show 10≤k by omega)
  omega

theorem jade_log (pos : 0<e) (bound : 2^k*e<2^u) :
    Nat.log 2 e+k+1≤u := by
  have le := Nat.mul_le_mul_left (2^k) (Nat.pow_log_le_self 2 pos.ne')
  rw [←pow_add,add_comm k] at le
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (le.trans_lt bound)

#print axioms jade_bound
#print axioms jade_log

end FiveSeedForest
