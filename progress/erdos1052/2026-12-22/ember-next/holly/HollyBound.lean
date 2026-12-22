import HollyReturn

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

def HollyAvoid (f : ℕ) : Prop :=
  ∀b v : ℕ,f ≡ b [MOD 8*2^v] → 2*2^v≤b → b<3*2^v → False

theorem holly_gap (nine : 9≤q) (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (no : HollyAvoid f) (pos : 0<r) (dv : q^2∣2^r-1) : u<1040*r := by
  by_contra! high
  obtain ⟨b,v,hit,lo,hi⟩ := holly_pattern nine eq pos dv high
  exact no b v hit lo hi

theorem holly_first (nine : 9≤q) (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (no : HollyAvoid f) (pos : 0<r) (dv : q∣2^r-1) : u<1040*r*q := by
  rw [mul_assoc]
  exact holly_gap nine eq no (Nat.mul_pos pos (by omega)) (holly_raise pos dv)

#print axioms holly_gap
#print axioms holly_first

end FiveSeedForest
