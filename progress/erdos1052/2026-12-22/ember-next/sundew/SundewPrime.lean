import SundewRecord

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {c X Δ : ℤ}

theorem sundew_prime (bad : PoppyBad e d) (ep : e.Prime)
    (rep : (e:ℤ)=2^a+c) (co : c.natAbs≤2^L)
    (ap : 2≤a) (low : 2^(a-1)≤e) :
    let u := e-2*bayWidth d
    let g := e+4-4*bayHeight d
    2*a+Nat.log 2 a≤u+g+2*L+Nat.log 2 (2*g+3)+67 := by
  have keep := bad
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  obtain ⟨m,q,k,H⟩ := ginger_data D free ep fail
  have gp := ((gardenia_data D free).resolve_left fail.not_ge).2.2.2.2.1
  exact sundew_record keep H gp rep co ap low

theorem sundew_edge (bad : PoppyBad e d) (ep : e.Prime)
    (rep : (e:ℤ)=2^a+c) (co : c.natAbs≤2^L)
    (ap : 2≤a) (low : 2^(a-1)≤e) (edge : e+1=4*bayHeight d) :
    2*a+Nat.log 2 a≤e-2*bayWidth d+2*L+73 := by
  have hit := sundew_prime bad ep rep co ap low
  dsimp only at hit
  rw [show e+4-4*bayHeight d=3 by omega,show Nat.log 2 (2*3+3)=3 by decide] at hit
  omega

#print axioms sundew_prime
#print axioms sundew_edge

end FiveSeedForest
