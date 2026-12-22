import ZephyrSieve

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def ZephyrWitness (e g : ℕ) : Prop :=
  ∃ (F : NettleForest) (m : ℕ), m∈F.nodes ∧ (∀p∈F.nodes,m≤p) ∧
    Odd e ∧ F.value∣2^e+1 ∧ (F.cost m).Prime ∧ g=e+4-4*F.cost m ∧
    (e.Prime ∨ WoodruffAdmissible F e e.minFac)

theorem zephyr_witness_gap (hit : ZephyrWitness e g) : 3≤g ∧ Odd g := by
  obtain ⟨F,m,mm,least,odd,dvd,_,rfl,_⟩ := hit
  have := fern_forest F mm least odd dvd
  have := Nat.odd_iff.mp odd
  exact ⟨by omega,Nat.odd_iff.mpr (by omega)⟩

theorem zephyr_rough (hit : ZephyrWitness e g) (big : 256≤D)
    (hi : 4*D+g<e) (large : 256*D^4*g<e)
    (pp : p.Prime) (sm : p≤D) : ¬p∣e := by
  intro div
  obtain ⟨F,m,mm,least,odd,dvd,_,rfl,adm⟩ := hit
  rcases adm with ep|valid
  · have := (Nat.dvd_prime ep).mp div
    have := pp.two_le
    omega
  have prime := Nat.minFac_prime (show e≠1 by omega)
  have low := (Nat.minFac_le_of_dvd pp.two_le div).trans sm
  exact large.not_ge (woodruff_factor F mm least odd dvd prime.one_lt (Nat.minFac_dvd e)
    valid big low).le

open FiveNoFive FiveSuccessorCatalog

theorem zephyr_data {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d) :
    let e := padicValNat 2 n
    ZephyrWitness e (e+4-4*bayHeight d) := by
  intro e
  obtain ⟨F,m,_,val,_,mm,least,prime,_,ht,_⟩ := camellia_decode D free
  have res : e%6=1 := D.residue
  refine ⟨F,m,mm,least,Nat.odd_iff.mpr (by omega),?_,?_,?_,Or.inr (Or.inl (Or.inl prime))⟩
  · rw [val];exact free.2.1
  · rw [←ht];exact (camellia_leaf D free).2.1
  rw [ht]

#print axioms zephyr_witness_gap
#print axioms zephyr_rough
#print axioms zephyr_data

end FiveSeedForest
