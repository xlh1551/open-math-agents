import TracheliumCancel

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {R l m g u d p q : ℕ} {z : ℤ}

def TclLine (m g u p q : ℕ) (z : ℤ) : Prop :=
  z^2*g*((q:ℤ)-(1+2^u))=(z*2^((u+1)/2)-1)*(((2*m:ℕ):ℤ)*p)

noncomputable def tclFiber (R l m g u d : ℕ) (z : ℤ) : Finset ℕ :=
  (range (2^R)).filter fun x =>
    0<2*m ∧ 2*m≤2^l ∧ Odd d ∧ Odd (z*2^((u+1)/2)-1).natAbs ∧
      ∃ p q : ℕ, TclLine m g u p q z ∧ 2^u*d^2+1 ≡ d*q [MOD 2^(R+l)] ∧
        x=p*(m*p+g)%2^R

theorem tcl_fiber_card (R l m g u d : ℕ) (z : ℤ) :
    (tclFiber R l m g u d z).card≤1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨_,cp,cap,od,oz,p,q,line,md,rfl⟩ := mem_filter.mp hx
  obtain ⟨_,_,_,_,_,p',q',line',md',rfl⟩ := mem_filter.mp hy
  have same : q ≡ q' [MOD 2^(R+l)] := Nat.ModEq.cancel_left_of_coprime
    ((Nat.coprime_two_right.mpr od).pow_right _).symm (md.symm.trans md')
  unfold TclLine at line line'
  have hit := tcl_affine (R:=R) cp cap oz line line' same
  exact hit.mul ((hit.mul_left m).add_right g)

theorem tcl_fiber_mem (cp : 0<2*m) (cap : 2*m≤2^l) (od : Odd d)
    (ou : u%2=1) (line : TclLine m g u p q z)
    (md : 2^u*d^2+1 ≡ d*q [MOD 2^(R+l)]) :
    p*(m*p+g)%2^R∈tclFiber R l m g u d z := by
  have even : (2:ℤ)∣z*2^((u+1)/2) :=
    dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega : (u+1)/2≠0)) _
  have oz : Odd (z*2^((u+1)/2)-1).natAbs := Nat.odd_iff.mpr (by omega)
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),cp,cap,od,oz,p,q,line,md,rfl⟩

#print axioms tcl_fiber_card
#print axioms tcl_fiber_mem

end FiveSeedForest
