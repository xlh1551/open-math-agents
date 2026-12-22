import MagnoliaBand

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def MagnoliaWideGap (M R : ℕ) (E : Finset ℕ) : Prop :=
  (∀e∈E,100*M<e ∧ e≤200*M) ∧
    ∀e : ℕ,100*M<e → e≤200*M → e∉E →
      ∀L d c : ℕ,2*L+2≤R → 1<d → d∣2^e+1 → d<2^e+1 → e<2*c →
        L*2^c<elmDistance d (2^c)^2 ∨ AcaciaPair e d c

theorem magnolia_wide_gap (pos : 0<m) (room : 2*R^2<2^M) :
    MagnoliaWideGap M R (laurelBand M (magnoliaQ R m)) := by
  refine ⟨fun _ h => laurel_interval _ _ h,?_⟩
  intro e lo hi good L d c scale big dv proper upper
  by_cases gap : L*2^c<elmDistance d (2^c)^2
  · exact Or.inl gap
  have lim := Nat.pow_le_pow_right (by decide : 0<2) (show M≤c by omega)
  have self : R≤R^2 := by nlinarith
  obtain ⟨f,a,q,other,df,split,lt,ex,two,fit⟩ :=
    magnolia_wide_witness (by omega : 4*L<2^c) big dv proper upper (le_of_not_gt gap)
  rcases acacia_pair other df split lt two with bound | pair
  · have hit : q∈magnoliaQ R m := magnolia_member pos (fit.trans scale) (laurel_square df split lt ex)
    have sm : c-a<M := by
      apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      exact bound.trans_lt ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (fit.trans scale) 2)).trans_lt room)
    exact (good (magnolia_wide_mem lo hi df split lt ex two sm hit)).elim
  exact Or.inr pair.1

theorem magnolia_wide_exceptions (size : 7≤M) (big : 2^(15^h)≤R) (room : 2*R^2<2^M) :
    ∃E : Finset ℕ,3^(h^2)*E.card≤8*2^(h^2)*15^(2*h)*R ∧ MagnoliaWideGap M R E := by
  obtain ⟨T,sub,count⟩ := exists_subset_card_eq (magnolia_primes h)
  have odd : Odd ((15:ℕ)^h) := (show Odd (15:ℕ) from ⟨7,rfl⟩).pow
  refine ⟨_,?_,magnolia_wide_gap (by positivity : 0<15^h) room⟩
  have self : R≤R^2 := by nlinarith
  have card := magnolia_wide_card (by omega : 3≤M) (magnoliaQ R (15^h))
    (fun _ h => (magnolia_cap h).trans (by omega))
  rw [←count]
  apply (Nat.mul_le_mul_left _ card).trans
  rw [mul_left_comm]
  apply (Nat.mul_le_mul_left _ (magnolia_count odd big T sub)).trans
  rw [mul_comm 2 h,pow_mul 15 h]
  exact le_of_eq (by ring)

theorem magnolia_four (size : 64≤M) (le : R≤M^2) : 2*R^2<2^M := by
  have bound : M<2^(M/5) := by
    have := Nat.lt_two_pow_self (n:=M/5-3)
    have eq : 2^(M/5)=2^(M/5-3)*8 := by
      rw [show (8:ℕ)=2^3 by decide,←pow_add,Nat.sub_add_cancel (by omega)]
    omega
  apply (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left le 2)).trans_lt
  rw [←pow_mul]
  apply (Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_left bound (by decide : (2:ℕ)*2≠0)) (by decide : 0<2)).trans_le
  rw [←pow_mul,←pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem magnolia_factor (large : 9≤t) : 2^(2*t^2)≤2^(15^(4*t)) := by
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=t)).le 2)).trans
  rw [←pow_mul,←pow_succ']
  exact (Nat.pow_le_pow_right (by decide) (by omega : t*2+1≤4*t)).trans
    (Nat.pow_le_pow_left (by decide) _)

#print axioms magnolia_wide_gap
#print axioms magnolia_wide_exceptions
#print axioms magnolia_four
#print axioms magnolia_factor

end FiveSeedForest
