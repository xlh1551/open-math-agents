import PavoniaBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem qis_step (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (zero : pavC d a=0)
    (atwo : 2≤a) (ak : a≤k) (tk : t≤k) (wide : k+1≤2*a+2) (deep : k+1≤m)
    (line : jsnBottom q m k+pavC d k=2^k) :
    jsnBottom q m (k+1)+pavC d (k+1)=2^(k+1) ∧
    pavC d (k+1)=2*pavC d k ∧ jsnBottom q m (k+1)=2*jsnBottom q m k ∧
    pavY d m (k+1)=2*pavY d m k := by
  have nx := pav_pair bad H zero (by omega) (by omega) wide deep
  obtain ⟨b,_,nb,yb⟩ := pav_copy H (by omega) deep
  obtain ⟨i,_,ci⟩ := pav_child bad H deep
  rw [pow_succ'] at nx ⊢
  omega

theorem qis_double (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t)
    (floor : t/2≤a) (cap : a≤t-1) (zero : pavC d a=0)
    (wide : t+r≤2*a+2) (deep : t+r≤m) :
    jsnBottom q m (t+r)+pavC d (t+r)=2^(t+r) ∧
    pavC d (t+r)=2^r*pavC d t ∧ jsnBottom q m (t+r)=2^r*jsnBottom q m t ∧
    pavY d m (t+r)=2^r*pavY d m t := by
  induction r with
  | zero => simpa only [Nat.add_zero,pow_zero,one_mul,and_true] using pav_line bad H tp floor cap zero
  | succ r ih =>
    obtain ⟨line,c,n,y⟩ := ih (by omega) (by omega)
    obtain ⟨nl,cc,nn,yy⟩ := qis_step (k:=t+r) bad H zero (by omega) (by omega) (by omega) wide deep line
    rw [←Nat.add_assoc]
    refine ⟨nl,?_,?_,?_⟩
    · rw [cc,c,pow_succ',mul_assoc]
    · rw [nn,n,pow_succ',mul_assoc]
    · rw [yy,y,pow_succ',mul_assoc]

#print axioms qis_step
#print axioms qis_double

end FiveSeedForest
