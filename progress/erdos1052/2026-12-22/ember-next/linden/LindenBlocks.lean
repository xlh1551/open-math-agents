import LindenLink

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem linden_nonzero {X Y : ℕ} (nine : 9≤q) (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (legal : Ivy (f-1)) (base : 2^r=1+q*t) (wide : q≤2^r)
    (rp : 0<r) (high : 2^264*r≤u) (le : i+k+p<2^126)
    (hit : q^2+2^u+2^(lindenAt u r 0 i+256)*z ≡ 0 [MOD q^3])
    (mix : Y ≡ X+q^2*(k*p*t^2*z) [MOD q^3])
    (short : 2^255*elmDistance X Y<q^3) (pos : 0<elmDistance X Y) : False := by
  have cap : q^3≤2^(3*r) := by rw [mul_comm,pow_mul];exact Nat.pow_le_pow_left wide _
  obtain ⟨w,wl,lo,hi⟩ := linden_double pos short cap
  obtain ⟨j,A,B,jl,ab,bl,room,U,V,Z,c,m,small⟩ :=
    linden_second (k:=k) (p:=p) nine eq legal base wide rp high (by omega) (by omega) wl
  have shift := linden_shift (beech_odd eq (by omega)) base (by omega : i≤j) room hit c
  have link := linden_link mix m shift
  have up := Nat.mul_le_mul_right (2^w*elmDistance X Y) bl
  have low := Nat.le_mul_of_pos_left (2^w*elmDistance X Y) ab
  have hl : q^3≤2^255*(2^w*(A*B)*elmDistance X Y) := by
    rw [mul_comm (2^w) (A*B),mul_assoc (A*B)]
    omega
  have hu : 4*(2^w*(A*B)*elmDistance X Y)<q^3 := by
    rw [mul_comm (2^w) (A*B),mul_assoc (A*B)]
    omega
  exact linden_disjoint small hl hu link

theorem linden_zero {X Y : ℕ} (odd : Odd q)
    (hit : q^2+2^u+2^l*z ≡ 0 [MOD q^3])
    (mix : Y ≡ X+q^2*(k*p*t^2*z) [MOD q^3]) (zero : elmDistance X Y=0) :
    q∣k*p*t^2 := by
  unfold elmDistance at zero
  rw [show X=Y by omega] at mix
  have div := Nat.add_modEq_left_iff.mp mix.symm
  rw [show q^3=q^2*q by ring] at div
  have qp : 0<q := by have := Nat.odd_iff.mp odd;omega
  have first := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<q^2) div
  have rem := (dvd_pow_self q (by decide : 3≠0)).trans (Nat.modEq_zero_iff_dvd.mp hit)
  have both := dvd_mul_of_dvd_right rem (k*p*t^2)
  rw [mul_add,mul_left_comm (k*p*t^2) (2^l)] at both
  have more := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right first (2^l))).mpr both
  have final := ivy_cancel (n:=1) odd (by rw [pow_one];exact more) (by decide)
  rwa [pow_one] at final

#print axioms linden_nonzero
#print axioms linden_zero

end FiveSeedForest
