import WahlenbergiaPeriod

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def whgLift (R D w : ℕ) :=
  (range (2^R)).filter (fun y => D*(2*y) ≡ w [MOD 2^R])

theorem whg_lift_card (od : Odd D) (R w : ℕ) :
    (whgLift R D w).card≤2 := by
  have size : (whgLift R D w).card≤(range 2).card := by
    apply card_le_card_of_injOn (fun y => (2*y)/2^R)
    · intro y hy
      have h := mem_range.mp (mem_filter.mp hy).1
      apply mem_range.mpr
      exact (Nat.div_lt_iff_lt_mul (by positivity : 0<(2:ℕ)^R)).mpr (by omega)
    intro x hx y hy eq
    have same := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have md : (2*x)%2^R=(2*y)%2^R :=
      Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_left.mpr od).pow_left R) same
    change (2*x)/2^R=(2*y)/2^R at eq
    have dx := Nat.mod_add_div (2*x) (2^R)
    rw [md,eq,Nat.mod_add_div] at dx
    omega
  rwa [card_range] at size

def whgTerm (neg : Bool) (R t : ℕ) := if neg then 2^R-t%2^R else t

def whgValue (neg : Bool) (R D m t z : ℕ) :=
  z*(m*(z-1)+2*D*whgTerm neg R t)

theorem whg_factor {neg : Bool} (per : WhgPeriod p D L)
    (shift : if neg then r+t=m*L else r=m*L+t) (R : ℕ) :
    2*D*r ≡ m*(p-1)+2*D*whgTerm neg R t [MOD 2^R] := by
  have pm : p-1=2*D*L := by rw [per.2.2.1,Nat.add_sub_cancel]
  rw [pm]
  cases neg
  · change r=m*L+t at shift
    change 2*D*r ≡ m*(2*D*L)+2*D*t [MOD 2^R]
    rw [shift,show 2*D*(m*L+t)=m*(2*D*L)+2*D*t by ring]
  change r+t=m*L at shift
  have inv : 2^R-t%2^R+t ≡ 0 [MOD 2^R] := by
    apply (((Nat.mod_modEq t (2^R)).symm).add_left (2^R-t%2^R)).trans
    rw [Nat.sub_add_cancel (Nat.mod_lt _ (by positivity : 0<(2:ℕ)^R)).le]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  apply Nat.ModEq.add_right_cancel' (2*D*t)
  rw [←mul_add,shift,add_assoc,←mul_add,show 2*D*(m*L)=m*(2*D*L) by ring]
  simpa only [whgTerm, if_true, mul_zero,add_zero] using ((inv.mul_left (2*D)).add_left (m*(2*D*L))).symm

theorem whg_lift_mem {neg : Bool} (base : 1≤R) (op : Odd p) (fac : e=p*r)
    (per : WhgPeriod p D L) (shift : if neg then r+t=m*L else r=m*L+t) :
    e%2^R ∈ whgLift R D (whgValue neg R D m t (p%2^R)) := by
  have rp := Nat.mod_modEq p (2^R)
  have nz : 0<p%2^R := by
    have md : (p%2^R)%2=1 := (show (p%2^R)%2=p%2 from rp.of_dvd (pow_dvd_pow 2 base)).trans
      (Nat.odd_iff.mp op)
    omega
  have pp := Nat.odd_iff.mp op
  have step : p%2^R-1 ≡ p-1 [MOD 2^R] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [Nat.sub_add_cancel nz,Nat.sub_add_cancel (by omega : 1≤p)]
    exact rp
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
  apply (((Nat.mod_modEq e (2^R)).mul_left 2).mul_left D).trans
  rw [fac,show D*(2*(p*r))=p*(2*D*r) by ring]
  exact rp.symm.mul ((whg_factor per shift R).trans
    ((step.symm.mul_left m).add_right (2*D*whgTerm neg R t)))

#print axioms whg_lift_card
#print axioms whg_factor
#print axioms whg_lift_mem

end FiveSeedForest
