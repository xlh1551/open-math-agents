import BeechWalk

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem beech_peel (odd : Odd q) (miss : ¬q^n∣q*H*x) :
    ∀k : ℕ,0<k → k≤8 → ¬q^n∣k*(H*x) := by
  intro k kp kl dv
  have hit := aspen_peel odd kp (show k<3^(1+1) by omega) dv
  rw [pow_one,←mul_assoc] at hit
  exact miss hit

theorem beech_lift (odd : Odd q) (eq : 2^r=1+q^2*t) (nd : ¬q∣t)
    (dp : 0<d) (dl : d≤8) (dv : q∣d*t) :
    ∃z,¬q∣z ∧ 2^(r*d)=1+q^3*z := by
  obtain ⟨b,hb⟩ := dv
  have qp : 0<q := by have := Nat.odd_iff.mp odd;omega
  have nb : ¬q∣b := by
    intro bad
    have link : q^2∣d*t := by rw [sq,hb];exact mul_dvd_mul_left _ bad
    have cut := aspen_peel odd dp (show d<3^(1+1) by omega) link
    rw [pow_one,sq] at cut
    exact nd (Nat.dvd_of_mul_dvd_mul_left qp cut)
  obtain ⟨y,step⟩ := hazel_binomial (q^2*t) d
  refine ⟨b+q*(t^2*y),?_,?_⟩
  · intro hit
    exact nb ((Nat.dvd_add_iff_left (dvd_mul_right q _)).mpr hit)
  rw [pow_mul,eq,step,show d*(q^2*t)=q^2*(d*t) by ring,hb]
  ring

theorem beech_first (odd : Odd q) (no : ¬∃d : ℕ,0<d ∧ d≤8 ∧ q∣d*t) (u : ℕ) :
    ∀k : ℕ,0<k → k≤8 → ¬q^3∣k*(q^2*t*alderPoly (q^2) (2^u) 2) := by
  intro k kp kl dv
  have qp : 0<q := by have := Nat.odd_iff.mp odd;omega
  have cat : alderCatalan 1=1 := by rw [alder_recur 0];simp [alderCatalan]
  have poly : alderPoly (q^2) (2^u) 2=q^2+2^u := by
    rw [alder_step _ _ 1,alder_one,cat,mul_one,one_mul,pow_one]
  rw [poly,show k*(q^2*t*(q^2+2^u))=q^2*(k*t*q^2+k*t*2^u) by ring,
    show q^3=q^2*q by ring] at dv
  have both := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<q^2) dv
  have hit := (Nat.dvd_add_iff_right
    (dvd_mul_of_dvd_right (dvd_pow_self q (by decide : 2≠0)) (k*t))).mpr both
  exact no ⟨k,kp,kl,((Nat.coprime_two_right.mpr odd).pow_right u).dvd_of_dvd_mul_right hit⟩

#print axioms beech_peel
#print axioms beech_lift
#print axioms beech_first

end FiveSeedForest
