import MagnoliaBox
import MagnoliaPrime

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def MagnoliaGap (M : ℕ) (E : Finset ℕ) : Prop :=
  (∀e∈E,100*M<e ∧ e≤200*M) ∧
    ∀e : ℕ,100*M<e → e≤200*M → e∉E →
      ∀L d c : ℕ,2*L+2≤M → 1<d → d∣2^e+1 → d<2^e+1 → e<2*c →
        L*2^c<elmDistance d (2^c)^2 ∨ AcaciaPair e d c

theorem magnolia_gap (size : 7≤M) (pos : 0<m) :
    MagnoliaGap M (laurelBand M (magnoliaQ M m)) := by
  refine ⟨fun _ h => laurel_interval _ _ h,?_⟩
  intro e lo hi good L d c scale big dv proper upper
  by_cases gap : L*2^c<elmDistance d (2^c)^2
  · exact Or.inl gap
  obtain ⟨f,a,q,other,df,split,lt,ex,two,fit⟩ :=
    laurel_witness lo scale big dv proper upper (le_of_not_gt gap)
  rcases acacia_pair other df split lt two with bound | pair
  · have hit : q∈magnoliaQ M m := magnolia_member pos (fit.trans scale) (laurel_square df split lt ex)
    exact (good (laurel_mem size lo hi df split lt ex two (by omega) bound hit)).elim
  exact Or.inr pair.1

theorem magnolia_period (size : 7≤M) (odd : Odd m) (big : 2^m≤M)
    (T : Finset ℕ) (sub : T⊆(2^m-1:ℕ).primeFactors) :
    ∃E : Finset ℕ,3^T.card*E.card≤8*2^T.card*m^2*M ∧ MagnoliaGap M E := by
  have pos : 0<m := by have := Nat.odd_iff.mp odd;omega
  refine ⟨_,?_,magnolia_gap size pos⟩
  have card := laurel_card (by omega : 3≤M) (magnoliaQ M m) (fun _ h => magnolia_cap h)
  apply (Nat.mul_le_mul_left _ card).trans
  rw [mul_left_comm]
  apply (Nat.mul_le_mul_left _ (magnolia_count odd big T sub)).trans
  exact le_of_eq (by ring)

theorem magnolia_exceptions (size : 7≤M) (big : 2^(15^h)≤M) :
    ∃E : Finset ℕ,3^(h^2)*E.card≤8*2^(h^2)*15^(2*h)*M ∧ MagnoliaGap M E := by
  obtain ⟨T,sub,count⟩ := exists_subset_card_eq (magnolia_primes h)
  have odd : Odd ((15:ℕ)^h) := (show Odd (15:ℕ) from ⟨7,rfl⟩).pow
  obtain ⟨E,cap,gap⟩ := magnolia_period size odd big T sub
  rw [count,←pow_mul,mul_comm h 2] at cap
  exact ⟨E,cap,gap⟩

#print axioms magnolia_gap
#print axioms magnolia_period
#print axioms magnolia_exceptions

end FiveSeedForest
