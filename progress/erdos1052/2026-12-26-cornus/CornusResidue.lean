import BetulaBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem crn_early (R : BtlRun e d u g m t f x q a) (ip : i≤2) :
    ¬7∣d-1+2^i ∧ ¬7∣2^i*((d-1)/2^u)+1 := by
  have big := R.main.large
  have no := saffron_avoid R.bad (by decide : Nat.Prime 7) (by decide)
    (ulmus_small R.bad (by omega))
  have lb := R.lb
  constructor
  · have dv := (pow_dvd_pow 2 (show i≤24 by omega)).trans (arb_power R.bad R.main R.tp R.head)
    intro h
    have split : 2^i*((d-1)/2^i+1)=d-1+2^i := by rw [Nat.mul_succ,Nat.mul_div_cancel' dv]
    rw [←split] at h
    exact no i (((by decide : Nat.Prime 7).dvd_mul.mp h).resolve_left
      (lav_nopow (by decide : Nat.Prime 7) (by decide) i))
  rw [←btl_base R (by omega : i≤a+2-t)]
  exact no _

theorem crn_seven (R : BtlRun e d u g m t f x q a) :
    d%7=3 ∧ (d-1)/2^u%7=0 := by
  obtain ⟨_,_,tr,hr,_⟩ := btl_survive R
  have big := R.main.main.big
  have tp := R.tp
  have off := R.main.offset
  have ux := R.main.ux
  have gr := R.main.grade
  have sc := R.main.scale
  have sp := R.main.main.split
  have lt := R.main.main.lt
  have six := btl_six R
  have eq := cms_shift R.main
  rw [R.low] at eq
  have df := R.main.main.df
  have cyc : 2^3 ≡ 1 [MOD 7] := by decide
  have mul : d*f ≡ 2^1+1 [MOD 7] := by
    rw [df]
    exact (wei_reduce cyc (by omega : 1=e%3)).add_right 1
  have add : (d-1)/2^u+f ≡ 2^2+2^2 [MOD 7] := by
    rw [eq]
    exact (wei_reduce cyc (by omega : 2=(x+1)%3)).add (wei_reduce cyc (by omega : 2=(t-3)%3))
  have tab : ∀ D F : Fin 7, D.val*F.val%7=3 → D.val≠0 → D.val≠6 → D.val≠4 →
      F.val≠2 → F.val≠5 → F.val≠3 → D.val=3 ∧ F.val=1 := by decide +kernel
  have h0 := crn_early R (by decide : 0≤2)
  have h1 := crn_early R (by decide : 1≤2)
  have h2 := crn_early R (by decide : 2≤2)
  unfold Nat.ModEq at mul add
  rw [Nat.mul_mod] at mul
  have res := tab ⟨d%7,by omega⟩ ⟨f%7,by omega⟩ mul
  simp only at res
  omega

theorem crn_thirteen (R : BtlRun e d u g m t f x q a) :
    (d-1)/2^u%13=4 := by
  obtain ⟨_,_,tr,hr,er⟩ := btl_survive R
  have tp := R.tp
  have md := btl_mod R (by decide : 2^12 ≡ 1 [MOD 13]) (by decide)
  rw [show (2*bayHeight d+t-2)%12=11 by omega,show (t-3)%12=8 by omega,
    show e%12=7 by omega] at md
  unfold Nat.ModEq at md
  omega

#print axioms crn_early
#print axioms crn_seven
#print axioms crn_thirteen

end FiveSeedForest
