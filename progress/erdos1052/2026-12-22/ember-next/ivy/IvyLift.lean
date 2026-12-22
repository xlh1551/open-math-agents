import IvyPairs

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem ivy_poly (q u : ℕ) : alderPoly (q^2) (2^u) 2=q^2+2^u := by
  have cat : alderCatalan 1=1 := by rw [alder_recur 0];simp [alderCatalan]
  rw [alder_step _ _ 1,alder_one,cat,mul_one,one_mul,pow_one]

theorem ivy_cancel (odd : Odd q) (dv : q^n∣z*(q^2+2^u)) (le : n≤2) : q^n∣z := by
  rw [mul_add] at dv
  have hit := (Nat.dvd_add_iff_right
    (dvd_mul_of_dvd_right (pow_dvd_pow q le) z)).mpr dv
  exact (((Nat.coprime_two_right.mpr odd).pow_right u).pow_left n).dvd_of_dvd_mul_right hit

theorem ivy_lift (base : 2^r=1+q*t) (dv : q∣b*t^2) :
    ∃H : ℕ,2^(r*b)=1+H ∧ q^3∣H^2 := by
  obtain ⟨y,eq⟩ := hazel_binomial (q*t) b
  refine ⟨b*(q*t)+(q*t)^2*y,by rw [pow_mul,base,eq,add_assoc],?_⟩
  obtain ⟨x,hx⟩ := dv
  refine ⟨b*x+2*b*t^3*y+q*t^4*y^2,?_⟩
  calc
    _ = q^2*b*(b*t^2)+q^3*(2*b*t^3*y+q*t^4*y^2) := by ring
    _ = _ := by rw [hx];ring

theorem ivy_gap (nine : 9≤q) (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (no : HollyAvoid f) (pos : 0<r) (base : 2^r=1+q*t) (bp : 0<b) (dv : q∣b*t^2) :
    u<1040*(r*b) := by
  have rp := Nat.mul_pos pos bp
  obtain ⟨H,step,sqH⟩ := ivy_lift base dv
  by_cases full : q^2∣H
  · exact holly_gap nine eq no rp (by rw [step,Nat.add_sub_cancel_left];exact full)
  by_contra! high
  have odd := beech_odd eq (by omega)
  have bound : q≤2^(r*b) := by
    have low : 1<2^r := one_lt_pow₀ (by decide) pos.ne'
    have tp : 0<t := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at base;omega)
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_mul_of_pos_right r bp))
    have := Nat.le_mul_of_pos_right q tp
    omega
  have miss : ¬q^3∣q*H*alderPoly (q^2) (2^u) 2 := by
    intro hit
    rw [ivy_poly,show q^3=q*q^2 by ring,mul_assoc] at hit
    exact full (ivy_cancel odd (Nat.dvd_of_mul_dvd_mul_left (by omega : 0<q) hit) le_rfl)
  have size : q^3≤2^(4*(r*b)) := by
    apply (Nat.pow_le_pow_left bound 3).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨x,v,hit,lo,hi⟩ := holly_expose (j:=1) nine eq rp high bound (by omega)
    size (by omega : r*b≤8*(r*b)) step (dvd_mul_of_dvd_left sqH _) (beech_peel odd miss)
  exact no x v hit lo hi

#print axioms ivy_poly
#print axioms ivy_cancel
#print axioms ivy_lift
#print axioms ivy_gap

end FiveSeedForest
