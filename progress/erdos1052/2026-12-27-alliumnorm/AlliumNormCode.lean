import AlchemillaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {U V A B k c d l T : ℕ}

def allmNorm (z : ℕ×ℕ) : ℕ := z.1^2+z.1*z.2+z.2^2

def allmPairs (S : Finset (ℕ×ℕ)) : Finset ((ℕ×ℕ)×(ℕ×ℕ)) :=
  (S ×ˢ S).filter fun a => allmNorm a.1=allmNorm a.2

def allmForward (S : Finset (ℕ×ℕ)) : Finset ((ℕ×ℕ)×(ℕ×ℕ)) :=
  (allmPairs S).filter fun a => a.2.1<a.1.1

def AllmFits (a : (ℕ×ℕ)×(ℕ×ℕ)) (w : ℕ×ℕ×ℕ×ℕ) : Prop :=
  a.1.1=a.2.1+w.2.2.1*w.1 ∧ a.2.2=a.1.2+w.2.2.1*w.2.1 ∧
  2*(a.1.1+a.2.1)+(a.1.2+a.2.2)=w.2.1*w.2.2.2 ∧
  (a.1.1+a.2.1)+2*(a.1.2+a.2.2)=w.1*w.2.2.2

theorem allm_unique {a b : (ℕ×ℕ)×(ℕ×ℕ)} {w : ℕ×ℕ×ℕ×ℕ}
    (ha : AllmFits a w) (hb : AllmFits b w) : a=b := by
  obtain ⟨a₁,a₂,a₃,a₄⟩ := ha
  obtain ⟨b₁,b₂,b₃,b₄⟩ := hb
  exact Prod.ext (Prod.ext (by omega) (by omega)) (Prod.ext (by omega) (by omega))

theorem allm_down (eq : U^2+U*V+V^2=A^2+A*B+B^2) (lt : A<U) : V<B := by
  by_contra! bad
  have sq := Nat.pow_lt_pow_left lt (by decide : 2≠0)
  have le := Nat.pow_le_pow_left bad 2
  have cross := Nat.mul_le_mul lt.le bad
  omega

theorem allm_split (lt : A<U) (gt : V<B) :
    ∃ c d k : ℕ, 0<c ∧ 0<d ∧ 0<k ∧ c.Coprime d ∧ U=A+k*c ∧ B=V+k*d := by
  let k := (U-A).gcd (B-V)
  have kp : 0<k := Nat.gcd_pos_of_pos_left _ (by omega : 0<U-A)
  have u : U-A=k*((U-A)/k) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left (U-A) (B-V))).symm
  have b : B-V=k*((B-V)/k) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right (U-A) (B-V))).symm
  refine ⟨(U-A)/k,(B-V)/k,k,?_,?_,kp,Nat.coprime_div_gcd_div_gcd kp,by omega,by omega⟩
  · by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,mul_zero] at u
    omega
  · by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,mul_zero] at b
    omega

-- Equal norms impose a second relation, this time on the coordinate sums.
theorem allm_sums (eq : U^2+U*V+V^2=A^2+A*B+B^2)
    (cp : 0<c) (kp : 0<k) (co : c.Coprime d) (u : U=A+k*c) (b : B=V+k*d) :
    ∃ l : ℕ, 0<l ∧ 2*(U+A)+(V+B)=d*l ∧ (U+A)+2*(V+B)=c*l := by
  have rel : c*(2*(U+A)+(V+B))=d*((U+A)+2*(V+B)) := by
    apply Nat.eq_of_mul_eq_mul_left kp
    rw [u,b] at eq ⊢
    nlinarith only [eq]
  have dv : c∣(U+A)+2*(V+B) :=
    co.dvd_of_dvd_mul_left (by rw [←rel];exact dvd_mul_right _ _)
  obtain ⟨l,yl⟩ := dv
  have pos : 0<k*c := Nat.mul_pos kp cp
  refine ⟨l,?_,?_,yl⟩
  · by_contra! bad
    rw [show l=0 by omega,mul_zero] at yl
    omega
  apply Nat.eq_of_mul_eq_mul_left cp
  rw [rel,yl]
  ring

#print axioms allm_unique
#print axioms allm_down
#print axioms allm_split
#print axioms allm_sums

end FiveSeedForest
