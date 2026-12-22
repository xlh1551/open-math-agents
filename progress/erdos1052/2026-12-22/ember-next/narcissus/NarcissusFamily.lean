import NarcissusFactors

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

def NarcissusGood (N e : ℕ) : Prop :=
  1<e ∧ (∀ p : ℕ, p.Prime → p∣e → N<p ∧ p%6=1) ∧
    ∀ {n d : ℕ} {S : Finset ℕ}, Data n S → CamelliaFree n S d →
      padicValNat 2 n=e → 4*bayHeight d+Nat.log 2 e≤e+1

theorem narcissus_good (large : 3≤N) (size : 8*N≤u) (div : primorial N∣u) :
    N<kerriaE (narcissusX u) ∧ NarcissusGood N (kerriaE (narcissusX u)) := by
  have gt : N<kerriaE (narcissusX u) := by unfold kerriaE narcissusX;omega
  have ev := (Nat.prime_two.dvd_primorial_iff.mpr (by omega : 2≤N)).trans div
  refine ⟨gt,by omega,fun _ pp hit => narcissus_factors large size div pp hit,?_⟩
  intro n d S D free eq
  exact narcissus_height D free (by omega) ev eq

theorem narcissus_mono (good : NarcissusGood N e) (lo : B≤N) : NarcissusGood B e := by
  refine ⟨good.1,?_,good.2.2⟩
  intro p pp hit
  obtain ⟨lt,z⟩ := good.2.1 p pp hit
  exact ⟨lo.trans_lt lt,z⟩

theorem narcissus_kerria (good : NarcissusGood N e) : KerriaGood N e := by
  refine ⟨good.1,good.2.1,?_⟩
  intro n d S D free eq
  have := good.2.2 D free eq
  omega

#print axioms narcissus_good
#print axioms narcissus_mono
#print axioms narcissus_kerria

end FiveSeedForest
