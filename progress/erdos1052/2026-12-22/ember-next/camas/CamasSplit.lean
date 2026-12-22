import CamasApprox

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {S : Finset ℕ} {f : ℕ → ℤ} {W C : ℤ}

def cmLow (S : Finset ℕ) (a : ℕ) := S.filter (· ≤ a)

def cmHigh (S : Finset ℕ) (a T : ℕ) := S.filter (fun i => a+T< i)

def cmMid (S : Finset ℕ) (a T : ℕ) := S.filter (fun i => a< i ∧ i≤a+T)

theorem cm_split (S : Finset ℕ) (a T : ℕ) (g : ℕ → ℤ) :
    ∑ i ∈ S, g i=(∑ i ∈ cmLow S a, g i)+(∑ i ∈ cmMid S a T, g i)+
      (∑ i ∈ cmHigh S a T, g i) := by
  unfold cmLow cmMid cmHigh
  rw [sum_filter,sum_filter,sum_filter,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  split_ifs <;> omega

theorem cm_low (few : S.card < 2^(s+1)) (size : ∀ i ∈ S, |f i|≤2^p)
    (start : |C|≤2^p)
    (gap : ∀ i ∈ S, i≤a → i≤a-2*T) :
    |C+∑ i ∈ cmLow S a, wwValue f i|≤2^(a-2*T+p+s+2) := by
  have sub : cmLow S a ⊆ S := filter_subset _ _
  have value := cm_value ((card_le_card sub).trans_lt few) (fun i hi => size i (sub hi))
    (fun i hi => gap i (sub hi) (mem_filter.mp hi).2)
  exact (crocus_sum start value).trans (crocus_pow (by omega))

theorem cm_mid (few : S.card < 2^(s+1)) (size : ∀ i ∈ S, |f i|≤2^p)
    (nz : WwNonzero S (wwValue f)) (mark : a+T ∈ S) (tp : 0<T) :
    let B := ∑ i ∈ cmMid S a T, wwValue f i
    B≠0 ∧ (2:ℤ)^a∣B ∧ |B|≤2^(a+T+s+1+p) := by
  have sub : cmMid S a T ⊆ S := filter_subset _ _
  have val := cm_value ((card_le_card sub).trans_lt few) (fun i hi => size i (sub hi))
    (fun i hi => (mem_filter.mp hi).2.2 : ∀ i ∈ cmMid S a T, i≤a+T)
  exact ⟨nz _ sub ⟨_,mem_filter.mpr ⟨mark,by omega,le_rfl⟩⟩,
    cm_dvd _ (fun i hi => (mem_filter.mp hi).2.1.le),val.trans (crocus_pow (by omega))⟩

#print axioms cm_split
#print axioms cm_low
#print axioms cm_mid

end FiveSeedForest
