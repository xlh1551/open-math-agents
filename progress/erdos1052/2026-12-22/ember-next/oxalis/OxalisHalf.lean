import OxalisForbidden

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem oxal_early (H : Sweetpea e d j h u g m q) (half : 2*w+1=u)
    (eight : A%8=7) (odd : Odd a) (eq : A*q+1=a*2^w) (large : 3≤w)
    (fit : A*a<2^w) : False := by
  have sol := nast_solution H eq half
  have oa : Odd A := Nat.odd_iff.mpr (by omega)
  have oc : Odd (a^2+2^1*A^2) := by
    have := oxal_sq odd
    rw [pow_one]
    exact Nat.odd_iff.mpr (by omega)
  have sm := (Nat.mul_le_mul_left A (show 1≤a from odd.pos)).trans_lt fit
  unfold nastSeries at sol
  obtain ⟨_,l₁,d₁,_⟩ := nast_digit (i:=3) (by omega : 0<w) H.legal sm
    (nast_odd (by omega : 0<w) oa odd) sol
  obtain ⟨_,l₂,d₂,_⟩ := nast_digit (i:=2) (by omega : 0<w) l₁ fit
    (nast_odd (by omega : 0<w) oa oc) d₁
  have low := (dvd_pow_self _ (by decide : (1:ℕ)+2≠0)).trans d₂
  rw [mul_add A (a^2+_),←add_assoc,mul_left_comm A (2^w)] at low
  have hit := (Nat.dvd_add_iff_left (dvd_mul_right (2^w) _)).mpr low
  exact oxal_forbidden ⟨_,l₂,hit⟩ (pow_dvd_pow _ large) (oxal_five_mod eight odd)

theorem oxal_half (H : Sweetpea e d j h u g m q) (dv : 2^w∣d+A)
    (size : A≤2^p) (half : 2*w+1=u) : u≤4*p+g := by
  by_contra! big
  have gap := H.gap
  have scale := H.scale
  have md := iris_inverse H.lower
  have zero := (nast_neg md (by omega : w≤u)).mp dv
  obtain ⟨a,eq⟩ := zero
  rw [mul_comm _ a] at eq
  have odd : Odd a := by
    by_contra no
    have even : 2∣a := by rw [Nat.odd_iff] at no;omega
    have low : 2^(w+1)∣d+A := by
      apply (nast_neg md (by omega : w+1≤u)).mpr
      rw [eq,pow_succ']
      exact mul_dvd_mul_right even _
    have := (sweetpea_bound H (by omega) (by omega) low size).1
    omega
  have de := H.eight
  have four : 4∣d+A := (pow_dvd_pow 2 (by omega : 2≤w)).trans dv
  have high : 3≤w := by
    by_contra! sm
    rw [show p=0 by omega,pow_zero] at size
    omega
  have eight : A%8=7 := by
    have low : 8∣d+A := (pow_dvd_pow 2 high).trans dv
    omega
  have pos : 0<A := by omega
  have small := (nast_scale size H.upper pos eq le_rfl (g:=g) (t:=1) (by omega) gap).1
  have cap := Nat.mul_le_mul size small
  rw [←pow_add] at cap
  have bound := cap.trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega : p+(p+m-w)≤w))
  have parity := Nat.odd_iff.mp ((Nat.odd_iff.mpr (by omega : A%2=1)).mul odd)
  have two := dvd_pow_self 2 (show w≠0 by omega)
  exact oxal_early H half eight odd eq high (by omega)

#print axioms oxal_early
#print axioms oxal_half

end FiveSeedForest
