import StarwortWindows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α δ : ℤ} {S : ℕ → Finset ℕ}

theorem starwort_lower (bad : PoppyBad e d) (legal : Ivy (d-1))
    (low : PeonyLower e d (bayWidth d) (bayHeight d) u q)
    (grade : g+4*bayHeight d=e+4) (oq : q%8=1)
    (scale : 2*m=u+g) (upper : q<2^m)
    (words : ∀ m i : ℕ, (d-1)/2^i%2^m∈S m)
    (split : u=2*w+t) (odd : Odd t)
    (size : δ.natAbs≤2^L) (md : (q:ℤ) ≡ δ [ZMOD 2^w])
    (gap : g+t+3≤w) : Quercus S (L+5) (w/(g+t+1)) := by
  let a := L+5
  let H := 2*(g+t+1)
  have ap : 5≤a := by unfold a;omega
  have hp : 2≤H := by unfold H;omega
  obtain ⟨near,area,fit⟩ := spirea_lower bad low rfl grade
  obtain ⟨od,big⟩ := spirea_signed legal (by have := low.big;omega)
    odd low.main split scale upper (by omega) gap oq md
  obtain ⟨P,α,op,pu,eq⟩ := starwort_sign md
  have qs : δ.natAbs<2^(a-2) := size.trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold a;omega))
  have ha := starwort_coefficient pu eq upper qs ap hp (by omega : 2*m=2*w+t+g) rfl
  have main := Int.natCast_modEq_iff.mpr low.main.symm
  push_cast at main
  rw [mul_comm (d:ℤ),show u=t+w*2 by omega,pow_add,pow_mul,add_comm _ 1] at main
  have time : w/(g+t+1)=2*w/H := (Nat.mul_div_mul_left _ _ (show 0<2 by decide)).symm
  exact starwort_windows bad legal words od op pu big ap hp time qs ha (by unfold H;omega)
    eq main (fun l cost => starwort_fit low.split near area split rfl cost) (by omega)

#print axioms starwort_lower

end FiveSeedForest
