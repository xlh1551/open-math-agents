import AspenIndex

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem aspen_factor (prev : ∀i<j,q^(2*i)∣H*alderCatalan i) (B : ℕ) :
    q^(2*j+1)∣(j+1)*q^3*H*alderPoly (q^2) B (j+1) := by
  have last : q^(2*j)∣q^2*(H*((j+1)*alderCatalan j)) := by
    cases j with
    | zero => simp
    | succ i =>
      rw [aspen_recurrence,show 2*(i+1)=2+2*i by omega,pow_add]
      apply mul_dvd_mul_left
      rw [mul_left_comm H]
      exact dvd_mul_of_dvd_right (prev i (by omega)) _
  have first := dvd_mul_of_dvd_right (aspen_prefix prev B) ((j+1)*q^2)
  have both := Nat.dvd_add first (dvd_mul_of_dvd_left last (B^j))
  rw [pow_succ',alder_step]
  rw [show (j+1)*q^3*H*(q^2*alderPoly (q^2) B j+alderCatalan j*B^j)=
    q*((j+1)*q^2*(H*(q^2*alderPoly (q^2) B j))+q^2*(H*((j+1)*alderCatalan j))*B^j) by ring]
  exact mul_dvd_mul_left q both

theorem aspen_three (h : ℕ) (large : 4≤h) : h+3<3^(h-2) := by
  induction h,large using Nat.le_induction with
  | base => decide
  | succ h h4 ih =>
    rw [show h+1-2=h-2+1 by omega,pow_succ]
    omega

theorem aspen_square (odd : Odd q) (large : 4≤h) (eq : H=q^h*t)
    (le : j≤h+2) (dv : q^n∣(j+1)*q^3*H*x) :
    q^n∣H^2*x := by
  have small := aspen_three h large
  have cap : j+1<3^(h-3+1) := by rw [show h-3+1=h-2 by omega];omega
  rw [mul_assoc (j+1),mul_assoc (j+1)] at dv
  have hit := aspen_peel odd (by omega : 0<j+1) cap dv
  rw [show q^(h-3)*(q^3*H*x)=q^(h-3)*q^3*(H*x) by ring,←pow_add,
    Nat.sub_add_cancel (by omega : 3≤h)] at hit
  rw [show H^2*x=q^h*(H*x)*t by rw [eq];ring]
  exact dvd_mul_of_dvd_left hit _

theorem aspen_two (odd : Odd q) (eq : H=q^3*t) (nd : ¬q∣t) (u : ℕ) :
    ¬q^5∣q*H*alderPoly (q^2) (2^u) 3 := by
  have qp : 0<q := by have := Nat.odd_iff.mp odd;omega
  apply aspen_miss (j:=2) odd _ _ u
  · have cat : alderCatalan 2=2 := by
      have c1 : alderCatalan 1=1 := by rw [alder_recur 0];simp [alderCatalan]
      have cs : 3*alderCatalan 2 = 6*alderCatalan 1 := aspen_recurrence 1
      rw [c1] at cs
      omega
    intro dv
    rw [cat,eq,show 2*2=3+1 by decide,pow_succ q 3,mul_assoc] at dv
    exact nd ((Nat.coprime_two_right.mpr odd).dvd_of_dvd_mul_right
      (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<q^3) dv))
  intro i il
  rw [eq]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow q (by omega)) _) _

#print axioms aspen_factor
#print axioms aspen_three
#print axioms aspen_square
#print axioms aspen_two

end FiveSeedForest
