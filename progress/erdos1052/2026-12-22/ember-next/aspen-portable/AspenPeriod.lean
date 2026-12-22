import AspenData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem aspen_period (odd : Odd q) (eq : N=q^n) (pos : 0<D)
    (miss : ¬N∣q*H*z) (hit : N∣D*H*z) :
    ∃g d t : ℕ, 0<g ∧ 9≤d ∧ d≤D ∧ N=g*d ∧ H*z=g*t ∧ t.Coprime d := by
  have qp : 0<q := by have := Nat.odd_iff.mp odd;omega
  have np : 0<N := by rw [eq];positivity
  let g := N.gcd (H*z)
  let d := N/g
  let t := H*z/g
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ np
  have nd : N=g*d := (Nat.mul_div_cancel' (Nat.gcd_dvd_left N (H*z))).symm
  have hz : H*z=g*t := (Nat.mul_div_cancel' (Nat.gcd_dvd_right N (H*z))).symm
  have cop : d.Coprime t := Nat.coprime_div_gcd_div_gcd gp
  have dm : ¬d∣q := by
    intro dv
    apply miss
    rw [mul_assoc,hz,mul_left_comm,nd]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_left dv _)
  rw [mul_assoc,hz,mul_left_comm,nd] at hit
  have dc : d∣D := cop.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left gp hit)
  refine ⟨g,d,t,gp,?_,Nat.le_of_dvd pos dc,nd,hz,cop.symm⟩
  have dn : d∣q^n := by rw [←eq,nd];exact dvd_mul_left _ _
  have dp : 0<d := Nat.pos_of_dvd_of_pos dn (by positivity)
  have ne : d≠1 := fun e => dm (by rw [e];exact one_dvd _)
  have od : d%2=1 := by
    by_contra! bad
    have := Nat.odd_iff.mp (show Odd (q^n) from odd.pow)
    have := (show 2∣d by omega).trans dn
    omega
  by_contra! small
  have prime : d.Prime := by interval_cases d <;> first | decide | omega
  exact dm (prime.dvd_of_dvd_pow dn)

theorem aspen_interval (gp : 0<g) (nine : 9≤d) (nd : N=g*d)
    (hz : H*z=g*t) (cop : t.Coprime d) :
    ∃i b : ℕ, i<d ∧ 2*N<8*b ∧ 8*b<3*N ∧ b+i*(H*z) ≡ z [MOD N] := by
  have margin : 8*g<N := by nlinarith only [gp,nd,Nat.mul_le_mul_left g nine]
  let b := N/4+1
  let u := z+N-b
  have base : b≤z+N := by unfold b;omega
  have link : z+N=b+u%g+g*(u/g) := by
    rw [add_assoc,Nat.mod_add_div]
    exact (Nat.add_sub_of_le base).symm
  have lo := Nat.mod_lt u gp
  obtain ⟨i,il,rem⟩ := Nat.exists_mul_mod_eq_of_coprime (u/g) cop (by omega)
  have lin : t*i ≡ u/g [MOD d] := rem
  have hit := lin.mul_left' g
  rw [←nd] at hit
  refine ⟨i,b+u%g,il,by unfold b;omega,by unfold b;omega,?_⟩
  calc
    _ = b+u%g+g*(t*i) := by rw [hz];ring
    _ ≡ b+u%g+g*(u/g) [MOD N] := hit.add_left _
    _ = z+N := link.symm
    _ ≡ z [MOD N] := Nat.add_modEq_left_iff.mpr (dvd_refl _)

#print axioms aspen_period
#print axioms aspen_interval

end FiveSeedForest
