import LindenDouble

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem linden_shift (odd : Odd q) (base : 2^r=1+q*t) (le : i≤j)
    (room : r*j+w+263≤u)
    (first : q^2+2^u+2^(lindenAt u r 0 i+256)*z ≡ 0 [MOD q^3])
    (second : q^2+2^u+2^(lindenAt u r w j+256)*y ≡ 0 [MOD q^3]) :
    y ≡ 2^w*z [MOD q] := by
  have step : 2^r ≡ 1 [MOD q] := by
    rw [base];exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
  have off : lindenAt u r w j+256+(w+r*(j-i))=lindenAt u r 0 i+256 := by
    have := Nat.mul_le_mul_left r le
    unfold lindenAt
    rw [Nat.mul_sub];omega
  have hit := (ivy_shift odd.pow first second off).of_dvd (dvd_pow_self q (by decide : 3≠0))
  rw [pow_add (2:ℕ) w,pow_mul] at hit
  exact hit.trans (by simpa using ((step.pow (j-i)).mul_left (2^w)).mul_right z)

theorem linden_link {X Y U V Z : ℕ}
    (h1 : Y ≡ X+q^2*(k*p*t^2*z) [MOD q^3])
    (h2 : V ≡ U+q^2*(k*B*(p*A)*t^2*Z) [MOD q^3])
    (shift : Z ≡ 2^w*z [MOD q]) :
    V+2^w*(A*B)*X ≡ U+2^w*(A*B)*Y [MOD q^3] := by
  let M := 2^w*(A*B)
  have hit := (shift.mul_left (k*B*(p*A)*t^2)).mul_left' (q^2)
  rw [←pow_succ] at hit
  have both := (h2.trans (hit.add_left U)).add_right (M*X)
  apply both.trans
  apply Nat.ModEq.trans _ ((h1.mul_left M).add_left U).symm
  apply congrArg (fun x => x % q^3)
  unfold M
  ring

#print axioms linden_shift
#print axioms linden_link

end FiveSeedForest
