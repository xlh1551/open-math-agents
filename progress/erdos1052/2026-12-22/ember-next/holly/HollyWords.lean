import HollyBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

def hollyWords : ℕ → Finset ℕ
  | 0 => {0}
  | t+1 => ((range 8).erase 2).biUnion fun d => (hollyWords t).image fun z => d+8*z

theorem holly_count (t : ℕ) : (hollyWords t).card≤7^t := by
  induction t with
  | zero => simp [hollyWords]
  | succ t ih =>
    rw [hollyWords]
    apply card_biUnion_le.trans
    have bound : ∀d : ℕ,((hollyWords t).image fun z => d+8*z).card≤7^t :=
      fun d => card_image_le.trans ih
    have c : ((range 8).erase 2).card=7 := by decide
    apply (sum_le_sum (fun d _ => bound d)).trans
    rw [sum_const,smul_eq_mul,c,pow_succ']

theorem holly_digit (no : HollyAvoid f) (i : ℕ) : f/2^i%8∈(range 8).erase 2 := by
  refine mem_erase.mpr ⟨?_,mem_range.mpr (Nat.mod_lt _ (by decide))⟩
  intro bad
  have eq : f%(8*2^i)=f%2^i+2^i*2 := by
    rw [mul_comm 8,Nat.mod_mul,bad]
  have low := Nat.mod_lt f (by positivity : 0<2^i)
  apply no (f%(8*2^i)) i (Nat.mod_modEq _ _).symm <;> omega

theorem holly_words (no : HollyAvoid f) (t i : ℕ) :
    f/2^i%2^(3*t)∈hollyWords t := by
  induction t generalizing i with
  | zero => rw [hollyWords,mul_zero,pow_zero,Nat.mod_one];exact mem_singleton_self _
  | succ t ih =>
    rw [hollyWords,show 3*(t+1)=3+3*t by omega,pow_add,show (2:ℕ)^3=8 by decide,Nat.mod_mul]
    refine mem_biUnion.mpr ⟨_,holly_digit no i,mem_image.mpr ⟨_,ih (i+3),?_⟩⟩
    rw [pow_add,Nat.div_div_eq_div_mul]
    rfl

theorem holly_match (V : Finset ℕ)
    (all : ∀i : ℕ,0< i → i≤V.card+1 → f/2^i%2^m∈V) :
    ∃i j : ℕ,0< i ∧ i<j ∧ j≤V.card+1 ∧ f/2^i%2^m=f/2^j%2^m := by
  have maps : Set.MapsTo (fun i => f/2^(i+1)%2^m) (range (V.card+1)) V := by
    intro i h
    have := mem_range.mp h
    exact all (i+1) (by omega) (by omega)
  obtain ⟨i,hi,j,hj,ne,eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp : V.card < (range (V.card+1)).card) maps
  have il := mem_range.mp hi
  have jl := mem_range.mp hj
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact ⟨i+1,j+1,by omega,by omega,by omega,eq⟩
  exact ⟨j+1,i+1,by omega,by omega,by omega,eq.symm⟩

#print axioms holly_count
#print axioms holly_digit
#print axioms holly_words
#print axioms holly_match

end FiveSeedForest
