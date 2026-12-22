import JacarandaTransfer

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem jacaranda_prime_record (H : GingerRecord e d j h u g m q k) (ep : e.Prime)
    (path : QuillPath d) (dp : 0<d) (odd : A%2=1) (low : c*k<A)
    (res : A*e ≡ c [MOD 2^w])
    (wide : Nat.log 2 e≤2*w) (short : w≤(u+3)/2) :
    18*Nat.log 2 (Nat.log 2 e)≤447+5*Nat.log 2 A := by
  have wu : w≤u := by have := H.far;omega
  have md : q+e*k ≡ 3 [MOD 2^w] :=
    (((Nat.mod_modEq e (2^w)).symm.mul_right k).add_left q).trans
      (quinoa_signed H.witness.eq wu short)
  have log : 0<Nat.log 2 e := Nat.le_log_of_pow_le (by decide) ep.two_le
  have inv := (iris_inverse H.witness.lower).of_dvd (pow_dvd_pow 2 wu)
  have hit := jacaranda_transfer inv md res (by omega)
  exact jacaranda_gain path (wattle_ivy H.witness.path) (jade_small_mod H.witness.dv dp).2.2
    odd (by omega) (by omega) hit log wide

theorem jacaranda_prime (bad : PoppyBad e d) (ep : e.Prime) (odd : A%2=1)
    (res : A*e ≡ c [MOD 2^((Nat.log 2 e+1)/2)])
    (high : 447+5*Nat.log 2 A<18*Nat.log 2 (Nat.log 2 e)) :
    let u := e-2*bayWidth d
    let s := Nat.log 2 e
    16*A≤17*c*2^(u-s) := by
  have path := quinoa_path bad
  have dp := (quill_facts bad).1.pos
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  obtain ⟨_,q,k,H⟩ := ginger_data D free ep fail
  have := H.dist
  have ge : A≤c*k := by
    by_contra! miss
    exact high.not_ge (jacaranda_prime_record H ep path dp odd miss res (by omega) (by omega))
  intro u s
  have cap := xenon_limit (a:=u-s) H.witness ep.pos (by unfold u s;omega)
  nlinarith only [Nat.mul_le_mul_left c cap,Nat.mul_le_mul_left 16 ge]

#print axioms jacaranda_prime_record
#print axioms jacaranda_prime

end FiveSeedForest
