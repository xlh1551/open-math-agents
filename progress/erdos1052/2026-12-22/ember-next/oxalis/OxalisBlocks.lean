import NasturtiumResult

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def Oxal (X P : ℕ) : Prop := ∃ x, Ivy x ∧ X∣x+1+P

structure OxalFive (X A a c : ℕ) : Prop where
  zero : Oxal X A
  one : Oxal X (A*a)
  two : Oxal X (A*(a^2+c))
  three : Oxal X (A*(a^3+3*a*c))
  four : Oxal X (A*(a^4+6*a^2*c+2*c^2))

theorem oxal_low (legal : Ivy x) (eq : x%X+1+D=X) : Oxal X D := by
  refine ⟨x,legal,?_⟩
  rw [show x+1+D=X*(x/X+1) by
    rw [mul_add,mul_one];have := Nat.mod_add_div x X;omega]
  exact dvd_mul_right _ _

theorem oxal_five (np : 0<n) (b : NastPrefix n x A a c) (oa : Odd A)
    (odd : Odd a) (room : A*(a^3+3*a*c)<2^n) : OxalFive (2^n) A a c := by
  have four : Odd (a^4+6*a^2*c+2*c^2) := by
    have h := Nat.odd_iff.mp (odd.pow : Odd (a^4))
    rw [show 6*a^2*c=6*(a^2*c) by ring]
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨eq,next,tail,_⟩ := nast_digit (i:=0) np b.three room (oa.mul four) b.tail
  simp only [zero_add,pow_one] at tail
  have first := b.d₀
  rw [mul_one] at first
  exact ⟨oxal_low b.zero first,oxal_low b.one b.d₁,oxal_low b.two b.d₂,
    oxal_low b.three eq,⟨_,next,tail⟩⟩

theorem oxal_cut (b : Oxal X A) (low : Y∣X) : Oxal Y A := by
  obtain ⟨x,legal,dv⟩ := b
  exact ⟨x,legal,low.trans dv⟩

#print axioms oxal_low
#print axioms oxal_five
#print axioms oxal_cut

end FiveSeedForest
