import HollyRead

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem holly_complexity (nine : 9≤q) (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (no : HollyAvoid f) (width : q≤2^m) (V : Finset ℕ)
    (all : ∀i : ℕ,0< i → i≤V.card+1 → f/2^i%2^m∈V)
    (room : V.card+1+m≤u) : ∃r : ℕ,0<r ∧ r≤V.card ∧ q∣2^r-1 ∧ u<1040*r*q := by
  obtain ⟨i,j,ip,lt,jl,same⟩ := holly_match V all
  have dv := holly_repeat (by omega) eq width ip lt (by omega) same
  exact ⟨j-i,by omega,by omega,dv,holly_first nine eq no (by omega) dv⟩

theorem holly_sparse (nine : 9≤q) (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (no : HollyAvoid f) (width : q≤2^(3*t)) : u<1040*7^t*q := by
  have count := holly_count t
  by_cases room : (hollyWords t).card+1+3*t≤u
  · obtain ⟨r,_,le,_,bound⟩ := holly_complexity nine eq no width (hollyWords t)
      (fun i _ _ => holly_words no t i) room
    exact bound.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le.trans count)))
  have := Nat.lt_pow_self (n:=t) (by decide : 1<7)
  have := Nat.le_mul_of_pos_right (1040*7^t) (by omega : 0<q)
  omega

theorem holly_limit (nine : 9≤q) (width : q≤2^(3*t))
    (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (side : 100*q<e → e≤4*2^u+q+4 ∧ HollyAvoid f) :
    e<2^(1041*7^t*q) := by
  have volume : q≤7^t*q := Nat.le_mul_of_pos_left _ (by positivity)
  have w := Nat.lt_two_pow_self (n:=1040*(7^t*q))
  have room := Nat.pow_le_pow_right (by decide : 0<2) (show 1040*(7^t*q)+3≤1041*(7^t*q) by omega)
  rw [pow_add _ _ 3] at room
  rw [mul_assoc]
  by_cases big : 100*q<e
  · obtain ⟨fit,no⟩ := side big
    have cap := Nat.pow_le_pow_right (by decide : 0<2) (holly_sparse nine eq no width).le
    rw [mul_assoc] at cap
    omega
  omega

#print axioms holly_complexity
#print axioms holly_sparse
#print axioms holly_limit

end FiveSeedForest
