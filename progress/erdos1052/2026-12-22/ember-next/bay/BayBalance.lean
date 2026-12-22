import AraliaForest
import WattleForest

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def bayCost (p : ℕ) := (p+1).factorization 2
def bayOdd (p : ℕ) := (p+1)/2^bayCost p
def bayKids (p : ℕ) := (bayOdd p).primeFactors

structure BayBalance (U : Finset ℕ) (j d : ℕ) : Prop where
  prime : ∀p∈U, Nat.Prime p
  residue : ∀p∈U, p%3=1
  width : j=∑p∈U,bayCost p
  balance : 2^j*(∏p∈U,p)=d*(∏p∈U,(p+1))

variable {U : Finset ℕ}

theorem bay_step (p : ℕ) : p+1=2^bayCost p*bayOdd p :=
  (Nat.ordProj_mul_ordCompl_eq_self (p+1) 2).symm

theorem bay_product (H : BayBalance U j d) : (∏p∈U,p)=d*(∏p∈U,bayOdd p) := by
  have eq := prod_congr (s₁:=U) rfl (fun p _ => bay_step p)
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,←H.width] at eq
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^j)
  rw [H.balance,eq,mul_left_comm d]

theorem bay_squarefree (H : BayBalance U j d) : Squarefree (∏p∈U,bayOdd p) := by
  have sq : Squarefree (∏p∈U,p) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq ne => ?_)
      (fun p hp => (H.prime p hp).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (H.prime p hp) (H.prime q hq)).mpr ne)
  rw [bay_product H] at sq
  exact Squarefree.squarefree_of_dvd (dvd_mul_left _ _) sq

theorem bay_positive (H : BayBalance U j d) (pm : p∈U) : 0<bayCost p := by
  have := H.residue p pm
  have odd := Nat.odd_iff.mp ((H.prime p pm).odd_of_ne_two (by omega))
  exact Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) (by omega)

#print axioms bay_step
#print axioms bay_product
#print axioms bay_squarefree
#print axioms bay_positive

end FiveSeedForest
