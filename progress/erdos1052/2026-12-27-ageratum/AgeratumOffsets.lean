import AgeratumAverage
import AgeratumSmooth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A C D n t x z : ℕ} {R S : Finset ℕ}

def agrResidue (D z p : ℕ) : ℕ := if p≤D then z else 0

-- A prime factor in (D,x] suffices. A larger factor of a composite
-- offset leaves a cofactor no greater than C, and the shift vanishes
-- modulo all primes through C.
theorem agr_offset (cd : C≤D) (dx : D≤x) (dv : C.factorial∣z)
    (hn : n∈Icc 1 (C*x)) (rough : ¬(∀ p : ℕ, p.Prime → p∣n → p≤D))
    (hit : n∈(Ioc x (C*x)).filter Nat.Prime →
      ∃ p : ℕ, p.Prime ∧ p≤D ∧ p∣n+z) :
    ∃ p : ℕ, p.Prime ∧ p≤x ∧ p∣n+agrResidue D z p := by
  obtain ⟨np,top⟩ := mem_Icc.mp hn
  push Not at rough
  obtain ⟨p,pp,pd,gt⟩ := rough
  by_cases px : p≤x
  · exact ⟨p,pp,px,by simpa [agrResidue,gt.not_ge] using pd⟩
  obtain ⟨b,eq⟩ := pd
  by_cases one : b=1
  · have same : n=p := by simpa [one] using eq
    obtain ⟨q,qp,qd,div⟩ := hit (mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨by omega,top⟩,by rw [same];exact pp⟩)
    exact ⟨q,qp,qd.trans dx,by simpa [agrResidue,qd] using div⟩
  have bp : 0<b := Nat.pos_of_mul_pos_left (show 0<p*b by omega)
  have bc : b≤C := by
    apply Nat.le_of_mul_le_mul_left _ pp.pos
    rw [←eq,mul_comm p C]
    exact top.trans (Nat.mul_le_mul_left C (by omega))
  obtain ⟨q,qp,qb⟩ := Nat.exists_prime_and_dvd one
  have qc := (Nat.le_of_dvd bp qb).trans bc
  have qn : q∣n := by rw [eq];exact dvd_mul_of_dvd_right qb p
  have qz := (Nat.dvd_factorial qp.pos qc).trans dv
  refine ⟨q,qp,qc.trans (cd.trans dx),?_⟩
  rw [agrResidue,if_pos (qc.trans cd)]
  exact dvd_add qn qz

theorem agr_spares (cp : 0<C) (tp : 0<t) (xx : x=2^(2*t))
    (cut : D=2^(16*C*C.factorial)) (cd : C≤D) (dx : D≤x)
    (smooth : 2*t*D.factorial*C*2^t≤x)
    (upper : t*((Ioc x (C*x)).filter Nat.Prime).card≤C*x) :
    ∃ (z : ℕ) (U : Finset ℕ), U.card≤x/t ∧
      ∀n∈Icc 1 (C*x), n∉U →
        ∃ p : ℕ, p.Prime ∧ p≤x ∧ p∣n+agrResidue D z p := by
  obtain ⟨S,small,cover⟩ := agr_smooth (D:=D) cp xx
  obtain ⟨z,R,dv,thin,hit⟩ := agr_thin cp cut cd upper
  refine ⟨z,S∪R,?_,?_⟩
  · have bound : 2*(t*S.card)≤x := by
      calc
        _ = 2*t*S.card := by ring
        _ ≤ 2*t*(D.factorial*C*2^t) := Nat.mul_le_mul_left _ small
        _ = 2*t*D.factorial*C*2^t := by ring
        _ ≤ x := smooth
    rw [mul_assoc 8 t R.card] at thin
    have total := Nat.mul_le_mul_left t (card_union_le S R)
    rw [mul_add] at total
    apply (Nat.le_div_iff_mul_le tp).mpr
    rw [mul_comm]
    omega
  intro n hn out
  have ns : n∉S := fun mem => out (mem_union_left _ mem)
  have nr : n∉R := fun mem => out (mem_union_right _ mem)
  exact agr_offset cd dx dv hn (fun all => ns (cover n hn all)) (fun pr => hit n pr nr)

theorem agr_block (above : x^2<A)
    (matchRes : ∀p≤x, Nat.Prime p → A ≡ agrResidue D z p [MOD p])
    (hit : ∃ p : ℕ, p.Prime ∧ p≤x ∧ p∣n+agrResidue D z p) :
    ¬(A+n).Prime := by
  intro prime
  obtain ⟨p,pp,px,dv⟩ := hit
  have md := (matchRes p px pp).add_left n
  have divides : p∣A+n := by
    rw [add_comm]
    exact Nat.modEq_zero_iff_dvd.mp (md.trans (Nat.modEq_zero_iff_dvd.mpr dv))
  have eq := (Nat.prime_dvd_prime_iff_eq pp prime).mp divides
  have xs : x≤x^2 := by nlinarith
  omega

#print axioms agr_offset
#print axioms agr_spares
#print axioms agr_block

end FiveSeedForest
