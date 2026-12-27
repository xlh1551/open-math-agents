import AngelicaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n e a b p q : ℕ} {S : Finset ℕ}

-- Specialize the odd-divisor argument of OddFiveSeeds to base two.
theorem aty_lift (ob : Odd b) (dv : a∣b) : 2^a+1∣2^b+1 := by
  obtain ⟨k,rfl⟩ := dv
  have ok := ob.of_dvd_nat (dvd_mul_left k a)
  simpa only [pow_mul,one_pow] using ok.nat_add_dvd_pow_add_pow (2^a) 1

theorem aty_prime (oe : Odd e) (large : 17≤e) (qp : q.Prime) (eq : 2^e+1=3*q) :
    e.Prime := by
  by_contra h
  obtain ⟨a,dv,lo,hi⟩ := Nat.exists_dvd_of_not_prime2 (by omega : 2≤e) h
  have oa := oe.of_dvd_nat dv
  have three : 3∣2^a+1 := by simpa only [one_pow] using oa.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨k,hk⟩ := three
  have div := aty_lift oe dv
  rw [eq,hk] at div
  have kq := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) div
  have low := Nat.pow_le_pow_right (by decide : 0<2) lo
  have high := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mpr hi
  rcases (Nat.dvd_prime qp).mp kq with h|h <;> omega

theorem aty_successor (D : Data n S) (qp : q.Prime) (qb : 3≤q)
    (eq : 2^padicValNat 2 n+1=3*q) (pp : p.Prime) (ne : p≠2) (dv : p∣q+1) : p∣n := by
  have hit : q∣2^padicValNat 2 n+1 := by rw [eq]; exact dvd_mul_left _ _
  have qn := to_n qp (by omega) (hit.trans (seed D))
  exact ordinary_successor D qp (by omega) (fun m => repeated_avoids_seed D m hit) qn pp ne dv

-- The quotient identity of TwigResidue and BirchIndex with an arbitrary odd divisor.
theorem aty_child (eq : 2^padicValNat 2 n+1=3*q) (split : padicValNat 2 n=b+2)
    (ob : Odd b) (dv : a∣b) : 2^a+1∣3*(q+1) := by
  have id : 3*(q+1)=4*(2^b+1) := by
    rw [split,pow_add] at eq
    norm_num1 at eq
    omega
  rw [id]
  exact dvd_mul_of_dvd_right (aty_lift ob dv) _

#print axioms aty_lift
#print axioms aty_prime
#print axioms aty_successor
#print axioms aty_child

end FiveSeedForest
