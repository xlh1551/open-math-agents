import KerriaCodes

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem kerria_unique {f : Finset ℕ → ℕ}
    (hf : ∀ S : Finset ℕ, S ⊆ Nat.primesLE y →
      f S<kerriaM y ∧ kerriaM y∣f S*(f S+1) ∧
      ∀ p ∈ Nat.primesLE y, (p∈S ↔ p∣f S)) :
    Set.InjOn (fun z : ℕ × Finset ℕ => kerriaE (f z.2+(z.1+1)*kerriaM y))
      ↑(range 63 ×ˢ (Nat.primesLE y).powerset) := by
  rintro ⟨i,S⟩ hi ⟨j,T⟩ hj hit
  have sub := mem_powerset.mp (mem_product.mp hi).2
  have sub' := mem_powerset.mp (mem_product.mp hj).2
  obtain ⟨s,_,code⟩ := hf S sub
  obtain ⟨t,_,code'⟩ := hf T sub'
  have eq : f S+(i+1)*kerriaM y=f T+(j+1)*kerriaM y := kerria_e_injective hit
  have base := congrArg (fun a => a%kerriaM y) eq
  rw [Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt s,Nat.mod_eq_of_lt t] at base
  have same : S=T := by
    ext p
    constructor
    · intro h
      exact (code' p (sub h)).mpr (base ▸ (code p (sub h)).mp h)
    intro h
    exact (code p (sub' h)).mpr (base.symm ▸ (code' p (sub' h)).mp h)
  rw [base] at eq
  have := Nat.eq_of_mul_eq_mul_right (kerria_mp y) (Nat.add_left_cancel eq)
  exact Prod.ext (by dsimp;omega) same

theorem kerria_count (large : 3≤y) :
    ∃ E : Finset ℕ, E.card=63*2^(Nat.primeCounting y) ∧
      ∀ e ∈ E, kerriaM y<e ∧ e<2^(4*y+20) ∧ KerriaGood y e := by
  obtain ⟨f,hf⟩ := kerria_codes y
  refine ⟨(range 63 ×ˢ (Nat.primesLE y).powerset).image
    (fun z => kerriaE (f z.2+(z.1+1)*kerriaM y)),?_,?_⟩
  · rw [card_image_of_injOn (kerria_unique hf),card_product,card_range,card_powerset,
      Nat.primesLE_card_eq_primeCounting]
  intro e he
  obtain ⟨⟨i,S⟩,hit,rfl⟩ := mem_image.mp he
  obtain ⟨hi,hs⟩ := mem_product.mp hit
  obtain ⟨lt,dv,_⟩ := hf S (mem_powerset.mp hs)
  obtain ⟨pos,small,div⟩ := kerria_lift lt dv (mem_range.mp hi)
  exact ⟨by
    have := Nat.mul_le_mul_right (kerriaM y) (Nat.le_add_left 1 i)
    dsimp only [kerriaE]
    omega,kerria_size pos small,kerria_quadratic large pos small div⟩

#print axioms kerria_unique
#print axioms kerria_count

end FiveSeedForest
