import RuelliaLast

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem rll_even {C S : ℕ → ℕ} (h : Rll C S l) (start : 1 ≤ i) (il : i≤l)
    (even : 2∣C i) : i%4=1 := by
  have tw : 2∣(2:ℕ)^i := dvd_pow_self 2 (by omega)
  rcases rll_shape h start il with eq|⟨r,r5,ri,rp,eq⟩
  · omega
  by_cases e : i=r
  · omega
  have div : 2∣(2:ℕ)^(i-r) := dvd_pow_self 2 (by omega)
  omega

theorem rll_nonzero {C S : ℕ → ℕ} (h : Rll C S l) (lp : 1≤l) : C l%15≠0 := by
  have m := rll_pow l
  rcases (rll_classify h lp).2 with ⟨md,eq⟩|⟨md,r,r5,rp,rl,eq⟩
  · omega
  have np := (rll_ratio r5 (show r≤l by omega) rp rfl rfl).2.2.1
  omega

theorem rll_length (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t)
    (floor : t/2≤a) (cap : a≤t-1) (zero : pavC d a=0) (nz : pavC d (a+1)≠0)
    (len : 2*a+2+l=m) : a+l<t := by
  have room := qis_room bad H tp floor cap zero
  have h := rll_data bad H tp floor cap zero nz len
  have last := rll_nonzero h (by omega)
  change pavC d (a+l)%15≠0 at last
  have one := (qis_double (r:=1) bad H tp floor cap zero (by omega) (by omega)).2.1
  rw [pow_one] at one
  have md := pav_double (pav_digit bad H (by omega) (by omega))
    (pav_digit bad H (by omega) (by omega)) one
  by_contra! long
  have far : t+2≤a+l := by
    have ht : a+l≠t := by intro eq; rw [eq] at last; exact last md.1
    have hx : a+l≠t+1 := by intro eq; rw [eq] at last; exact last md.2
    omega
  have ph := rll_phase bad H tp (pav_below bad H (by omega) zero floor)
  have ev1 : 2∣pavC d (a+(t-a+1)) := by
    rw [show a+(t-a+1)=t+1 by omega,one];exact dvd_mul_right _ _
  have i1 := rll_even h (by omega : 1 ≤ t-a+1) (by omega) ev1
  have more : t+2≤2*a+2 := by omega
  have two := (qis_double bad H tp floor cap zero more (by omega)).2.1
  have ev2 : 2∣pavC d (a+(t-a+2)) := by
    rw [show a+(t-a+2)=t+2 by omega,two]
    exact dvd_mul_of_dvd_left (by decide) _
  have i2 := rll_even h (by omega : 1 ≤ t-a+2) (by omega) ev2
  omega

#print axioms rll_even
#print axioms rll_nonzero
#print axioms rll_length

end FiveSeedForest
