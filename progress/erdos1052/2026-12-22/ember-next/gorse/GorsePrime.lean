import GorseTransfer

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {S : Finset ℕ}

theorem gorse_prime_record (H : GingerRecord e d j h u g m q k) (ep : e.Prime)
    (path : QuillPath d) (dp : 0<d) (odd : A%2=1) (high : 5*A≤c*k)
    (res : A*e ≡ c [MOD 2^w]) (low : c≤2^L)
    (wide : Nat.log 2 e≤2*w) (short : w≤(u+3)/2) :
    5*Nat.log 2 e+18*Nat.log 2 (Nat.log 2 e)≤5*(u+L)+455 := by
  have wu : w≤u := by have := H.far;omega
  have md : q+e*k ≡ 3 [MOD 2^w] :=
    (((Nat.mod_modEq e (2^w)).symm.mul_right k).add_left q).trans
      (quinoa_signed H.witness.eq wu short)
  have kbound := xenon_limit (a:=u-Nat.log 2 e) H.witness ep.pos (by omega)
  have ku : k≤2^(u-Nat.log 2 e+1) := by rw [pow_succ];omega
  have log : 0<Nat.log 2 e := Nat.le_log_of_pow_le (by decide) ep.two_le
  have dist := H.dist
  exact gorse_apply path (wattle_ivy H.witness.path) (jade_small_mod H.witness.dv dp).2.2
    odd log (by omega) wide
    (gorse_size H.witness.lower wu md res high (by omega) (by decide) low ku)

theorem gorse_prime (bad : PoppyBad e d) (ep : e.Prime) (odd : A%2=1)
    (high : 5*A≤6*c) (res : A*e ≡ c [MOD 2^((Nat.log 2 e+1)/2)]) (low : c≤2^L) :
    let s := Nat.log 2 e
    5*s+18*Nat.log 2 s≤5*(e-2*bayWidth d+L)+455 := by
  have path := quinoa_path bad
  have dp := (quill_facts bad).1.pos
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  obtain ⟨_,q,k,H⟩ := ginger_data D free ep fail
  have ge := quinoa_k H.witness ep D.residue
  have fit := high.trans (by rw [mul_comm];exact Nat.mul_le_mul_left c ge : 6*c≤c*k)
  have := H.dist
  exact gorse_prime_record H ep path dp odd fit res low (by omega) (by omega)

theorem gorse_height (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime) (odd : A%2=1)
    (high : 5*A≤6*c) (low : c≤2^L) :
    let e := padicValNat 2 n
    let s := Nat.log 2 e
    A*e ≡ c [MOD 2^((s+1)/2)] →
    5*(e-2*bayWidth d+L)+455<5*s+18*Nat.log 2 s →
    4*bayHeight d+s≤e+15 := by
  intro e s res narrow
  by_contra! fail
  exact narrow.not_ge (gorse_prime (d:=d) ⟨n,S,D,free,rfl,fail⟩ ep odd high res low)

#print axioms gorse_prime_record
#print axioms gorse_prime
#print axioms gorse_height

end FiveSeedForest
