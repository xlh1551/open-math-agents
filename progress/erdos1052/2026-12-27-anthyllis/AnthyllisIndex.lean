import AnthyllisFactor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n p q : ℕ} {S : Finset ℕ}

theorem aty_all (D : Data n S) (large : 17≤padicValNat 2 n)
    (qp : Nat.Prime q) (eq : 2^padicValNat 2 n+1=3*q) :
    ∃ f : ℕ, padicValNat 2 n=5*f+2 ∧ 3≤f ∧ f%6=1 ∧
      ∀ a : ℕ,a∣f → a%6=1 := by
  have qb : 3≤q := by
    have := Nat.pow_le_pow_right (by decide : 0<2) large
    omega
  let b := padicValNat 2 n-2
  have split : padicValNat 2 n=b+2 := by unfold b;omega
  have res : b%6=5 := by have := D.residue;omega
  have ob : Odd b := Nat.odd_iff.mpr (by omega)
  have five := aty_strip D qp qb eq split ob (dvd_refl b) res
  have no := aty_no_square D qp qb eq split ob
  obtain ⟨f,hf⟩ := five
  have fr : f%6=1 := by omega
  refine ⟨f,by omega,by omega,fr,?_⟩
  intro a dv
  have odd : ¬2∣a := fun d => (show ¬2∣f by omega) (d.trans dv)
  have three : ¬3∣a := fun d => (show ¬3∣f by omega) (d.trans dv)
  by_contra bad
  have ab : a∣b := dv.trans (by rw [hf];exact dvd_mul_left _ _)
  have af := aty_strip D qp qb eq split ob ab (by omega)
  exact no (by rw [hf]; exact Nat.mul_dvd_mul_left 5 (af.trans dv))

theorem aty_single (D : Data n S) (large : 17≤padicValNat 2 n)
    (qp : Nat.Prime q) (eq : 2^padicValNat 2 n+1=3*q) :
    (padicValNat 2 n).Prime ∧ ∃ f : ℕ, padicValNat 2 n=5*f+2 ∧ 3≤f ∧ f%6=1 ∧
      ∀ p : ℕ,p.Prime → p∣f → p%6=1 := by
  have oe : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by have := D.residue;omega)
  obtain ⟨f,split,low,res,all⟩ := aty_all D large qp eq
  exact ⟨aty_prime oe large qp eq,f,split,low,res,fun p _ => all p⟩

theorem aty_exclude (D : Data n S) (large : 17≤padicValNat 2 n)
    (qp : Nat.Prime q) (eq : 2^padicValNat 2 n+1=3*q)
    (pp : p.Prime) (big : 8192≤p) (small : p<padicValNat 2 n) :
    ¬p∣padicValNat 2 n ∧ (p%3=2 → ¬padicValNat 2 n ≡ 2 [MOD p]) := by
  obtain ⟨prime,f,split,_,_,all⟩ := aty_single D large qp eq
  constructor
  · intro dv
    exact small.ne ((Nat.prime_dvd_prime_iff_eq pp prime).mp dv)
  intro res bad
  rw [split] at bad
  have cut : p∣5*f := Nat.modEq_zero_iff_dvd.mp
    (Nat.ModEq.add_right_cancel' 2 (show 5*f+2 ≡ 0+2 [MOD p] from bad))
  rcases pp.dvd_mul.mp cut with p5|pf
  · have := Nat.le_of_dvd (by decide : 0<5) p5
    omega
  have := all p pp pf
  omega

#print axioms aty_all
#print axioms aty_single
#print axioms aty_exclude

end FiveSeedForest
