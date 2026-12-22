import NolanaRecurrence

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α β γ θ δ ξ η : ℤ} {f g b M : ℕ → ℤ}


theorem nolana_escape (pp : p.Prime) (pq : p∣Q) (pn : ¬(p:ℤ)∣P)
    (pc : ¬(p:ℤ)∣γ) (α β : ℤ) (lp : 0<l) (le : L=2^l-1) :
    ∃ n : ℕ, n+2≤2*l ∧ ¬(Q:ℤ)^(n+1)∣(L:ℤ)*P*ulmusCoeff α (β*Q) γ n := by
  have pr : (p:ℤ)∣Q := by exact_mod_cast pq
  obtain ⟨n,lo,hi,no⟩ := ulmus_interval pp pr pc α β (l-1)
  refine ⟨n,by omega,?_⟩
  intro dv
  have pd := ((pow_dvd_pow (p:ℤ) (show l≤n+1 by omega)).trans
    (pow_dvd_pow_of_dvd pr (n+1))).trans dv
  rw [mul_assoc] at pd
  have unit : ¬p∣(P*ulmusCoeff α (β*Q) γ n).natAbs := by
    intro h
    have hd : (p:ℤ)∣P*ulmusCoeff α (β*Q) γ n :=
      Int.natAbs_dvd_natAbs.mp (by rw [Int.natAbs_natCast];exact h)
    exact ((Nat.prime_iff_prime_int.mp pp).dvd_mul.mp hd).elim pn no
  have nat := Int.natAbs_dvd_natAbs.mpr pd
  rw [Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_natCast] at nat
  have dvL := ((pp.coprime_iff_not_dvd.mpr unit).pow_left l).dvd_of_dvd_mul_right nat
  have big := Nat.lt_two_pow_self (n:=l)
  have bound := Nat.le_of_dvd (show 0<L by omega) dvL
  have := Nat.pow_le_pow_left pp.two_le l
  omega

theorem nolana_first (pp : p.Prime) (pq : p∣Q) (pn : ¬(p:ℤ)∣P)
    (pc : ¬(p:ℤ)∣γ) (α β : ℤ) (lp : 0<l) (le : L=2^l-1) (ql : Q∣L) :
    let b := ulmusCoeff α (β*Q) γ
    ∃ n : ℕ, 0<n ∧ n+2≤2*l ∧ ¬(Q:ℤ)^(n+1)∣(L:ℤ)*P*b n ∧
      ∀ i<n, (Q:ℤ)^(i+1)∣(L:ℤ)*P*b i := by
  intro b
  have ex := nolana_escape pp pq pn pc α β lp le
  let n := Nat.find ex
  obtain ⟨bound,no⟩ := Nat.find_spec ex
  refine ⟨n,?_,bound,no,?_⟩
  · by_contra! h
    have eq : Nat.find ex=0 := Nat.eq_zero_of_le_zero h
    apply no
    rw [eq,pow_one]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by exact_mod_cast ql : (Q:ℤ)∣L) _) _
  intro i hi
  by_contra ne
  exact (Nat.find_min ex hi) ⟨by unfold n at hi;omega,ne⟩

#print axioms nolana_escape
#print axioms nolana_first

end FiveSeedForest
