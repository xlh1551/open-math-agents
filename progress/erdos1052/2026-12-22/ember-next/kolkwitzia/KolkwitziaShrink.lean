import KolkwitziaLift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {P Q : ℕ → ℕ} {W : ℕ}

theorem kol_rate (H : JncRun e d W r c z) (lg : 65536≤e)
    (fit : r+2≤bayHeight d) (inv : KolInv W r)
    (left : 507≤r) (right : 507≤z) (cp : 0<c) :
    632190237034787567177747793536046923325 * min r z < 2*c := by
  let w := min r z
  have wp : 0<w := lt_min (by omega) (by omega)
  have pow := Nat.pow_log_le_self 2 wp.ne'
  have dvd := kol_power H fit inv (pow.trans (min_le_left r z)) (pow.trans (min_le_right r z))
  have odd := (by decide +kernel :
    632190237034787567177747793536046923325∣2528760948139150268710991174144187693300).trans
    (jnc_many H lg left right)
  have cop := (show Nat.Coprime 632190237034787567177747793536046923325 2 by decide +kernel).pow_right
    (Nat.log 2 w)
  have bound := Nat.le_of_dvd cp (cop.mul_dvd_of_dvd_of_dvd odd dvd)
  have low := Nat.lt_pow_succ_log_self (by decide : 1<2) w
  rw [pow_succ] at low
  change 632190237034787567177747793536046923325*w<2*c
  clear odd dvd H
  omega

theorem kol_shrink (H : KolWords e d N P Q) (height : N+2≤bayHeight d)
    (room : b+r+c+z≤N) (inv : KolInv (Q b) r) (left : 507≤r) (right : 507≤z)
    (cp : 0<c) (small : c<60000000000*r)
    (lo : KolSpan P Q b r) (hi : KolSpan Q P (b+r) c) (last : KolSpan P Q (b+r+c) z) :
    100*z<r ∧ 60000000000*z≤c ∧ KolInv (Q (b+r+c)) z := by
  have gap : 2^r∣Q (b+r) := by rw [lo.2];exact dvd_mul_right _ _
  have run := kol_pair (kol_swap H) room gap hi last
  have keep : KolInv (Q (b+r)) r := by
    intro k le
    rw [lo.2]
    exact dvd_mul_of_dvd_right (inv k le) _
  have fit : r+2≤bayHeight d := by omega
  have bound := kol_rate run H.large fit keep left right cp
  have shrink : 100*z<r := by omega
  refine ⟨shrink,by omega,?_⟩
  rw [hi.1]
  exact kol_inherit run fit keep (by omega)

def KolResult (N : ℕ) : Prop :=
  ∃ r : ℕ, 0<r ∧ 2528760948139150268710991174144187693300∣r ∧
    65000000000*r≤N ∧ ∀ p : ℕ, jncPrimitive p → p≤60000000000*r+2 → p-1∣r

theorem kol_wide (H : KolWords e d N P Q) (size : 8*(N+2)≤e)
    (limit : b+65000000000*r≤N) (rp : 0<r) (wide : 60000000000*r≤c)
    (room : b+r+c≤N) (prior : 2^(60000000000*r)∣P b)
    (lo : KolSpan P Q b r) (hi : KolSpan Q P (b+r) c) : KolResult N := by
  have run := kol_pair H room prior lo hi
  refine ⟨r,rp,jnc_many run H.large (by omega) (by omega),by omega,?_⟩
  intro p test le
  exact jnc_period run test (by omega) (by omega) (by omega)

#print axioms kol_rate
#print axioms kol_shrink
#print axioms kol_wide

end FiveSeedForest
