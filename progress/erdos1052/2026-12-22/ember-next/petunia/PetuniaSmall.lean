import OxalisChain

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def petList : List ℕ := [7,15,31,63,127]

theorem pet_seven (b : Oxal X A) (dv : 128∣X) (eq : A%8=7) : A%128∈petList := by
  obtain ⟨x,h,m⟩ := oxal_cut b dv
  have list := oxal_window h 3
  have low := nerine_fifteen h
  have test : ∀ y∈oxalList, y%15=0 → 127-8*(y%16)∈petList := by decide +kernel
  have cap := test _ list (by norm_num;omega)
  rwa [show 127-8*(x/2^3%240%16)=A%128 by norm_num;omega] at cap

theorem pet_three (b : Oxal X A) (dv : 128∣X) (eq : A%8=3) : A%64=3 := by
  obtain ⟨x,h,m⟩ := oxal_cut b dv
  have list := oxal_window h 2
  have low := nerine_fifteen h
  have test : ∀ y∈oxalList, y%15=0 → y%2=1 → y%16=15 := by decide +kernel
  have cap := test _ list (by norm_num;omega) (by norm_num;omega)
  norm_num at cap
  omega

theorem pet_forbidden (b : OxalFive X A a (2^3*A^2)) (low : 128∣X)
    (eight : A%8=7) (alt : a%8=3 ∨ a%8=5) : False := by
  rcases alt with three|five
  · apply oxal_forbidden b.one ((by decide : 8∣128).trans low)
    rw [Nat.mul_mod,eight,three]
  have aa := pet_three b.one low (by rw [Nat.mul_mod,eight,five])
  have sq : a^2%8=1 := by rw [Nat.pow_mod,five]
  have f := pet_seven b.two low (by rw [Nat.mul_mod,eight,Nat.add_mod,sq,Nat.mul_mod (2^3)];norm_num)
  have check : ∀ x∈petList, ∀ y∈petList, (x*y)%128≠17 := by decide +kernel
  apply check _ (pet_seven b.zero low eight) _ f
  rw [←Nat.mul_mod,show A*(A*(a^2+2^3*A^2))=(A*a)^2+8*A^4 by ring]
  have e1 : (A*a)^2%128=9 := by
    have op : A*a%128=3 ∨ A*a%128=67 := by omega
    rw [Nat.pow_mod]
    rcases op with op|op <;> rw [op]
  have e2 : A^4%16=1 := by
    have op : A%16=7 ∨ A%16=15 := by omega
    rw [Nat.pow_mod]
    rcases op with op|op <;> rw [op]
  omega

#print axioms pet_seven
#print axioms pet_three
#print axioms pet_forbidden

end FiveSeedForest
