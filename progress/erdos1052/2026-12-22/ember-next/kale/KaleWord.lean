import JacarandaHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def kaleWord : ℕ → ℕ → Bool
  | 0, x => x%8 != 2 && x%16 != 6 && x/2%8 != 2
  | k+1, x => x%8 != 2 && x%16 != 6 && x%32 != 14 && kaleWord k (x/2)

theorem kale_bits (ok : Ivy x) (i : ℕ) :
    x/2^i%8 ≠ 2 ∧ x/2^i%16 ≠ 6 ∧ x/2^i%32 ≠ 14 := by
  have check : ∀ y ∈ ivyWords 8, y%8 ≠ 2 ∧ y%16 ≠ 6 ∧ y%32 ≠ 14 := by decide +kernel
  have t := check _ (ivy_words ok 8 i)
  rw [show (2:ℕ)^8=256 by decide] at t
  omega

theorem kale_valid (ok : Ivy x) (k i : ℕ) :
    kaleWord k (x/2^i%2^(k+4)) = true := by
  obtain ⟨a,b,c⟩ := kale_bits ok i
  induction k generalizing i with
  | zero =>
    have e := (kale_bits ok (i+1)).1
    rw [pow_succ,←Nat.div_div_eq_div_mul] at e
    simp only [kaleWord,Bool.and_eq_true,bne_iff_ne]
    norm_num
    omega
  | succ k ih =>
    have e := ih (i+1) (kale_bits ok _).1 (kale_bits ok _).2.1 (kale_bits ok _).2.2
    rw [pow_succ,←Nat.div_div_eq_div_mul] at e
    have nxt : x/2^i%2^(k+1+4)/2=x/2^i/2%2^(k+4) := by
      rw [show k+1+4=1+(k+4) by omega,pow_add,pow_one,Nat.mod_mul]
      omega
    rw [kaleWord,nxt,e]
    simp only [Bool.and_eq_true,bne_iff_ne]
    rw [Nat.mod_mod_of_dvd _ (show 8∣2^(k+1+4) from pow_dvd_pow 2 (by omega : 3≤k+1+4)),
      Nat.mod_mod_of_dvd _ (show 16∣2^(k+1+4) from pow_dvd_pow 2 (by omega : 4≤k+1+4)),
      Nat.mod_mod_of_dvd _ (show 32∣2^(k+1+4) from pow_dvd_pow 2 (by omega : 5≤k+1+4))]
    exact ⟨⟨⟨a,b⟩,c⟩,trivial⟩

#print axioms kale_bits
#print axioms kale_valid

end FiveSeedForest
