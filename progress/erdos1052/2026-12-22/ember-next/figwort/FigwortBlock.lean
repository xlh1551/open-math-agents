import EchinaceaWords

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W : ℤ}

theorem fg_local (per : CrocusPeriodic x 0 v q) (pos : 0<q) :
    ∃ A F : ℤ, 0≤A ∧ A≤2^q-1 ∧ 0≤F ∧ F≤2^q-1 ∧
      (2^q-1)*acInitial x v+A=2^v*F := by
  let Q := (2:ℤ)^q-1
  let B := acInitial x v
  let A := acInitial x q
  have qp : 1≤Q := (ac_bounds x pos).1
  have bounds (n : ℕ) : 0≤acInitial x n ∧ acInitial x n≤2^n-1 := by
    unfold acInitial
    have h : ((x%2^n:ℕ):ℤ)<2^n := by exact_mod_cast Nat.mod_lt x (by positivity : 0<2^n)
    exact ⟨by positivity,by omega⟩
  obtain ⟨ap,aq⟩ : 0≤A ∧ A≤Q := bounds q
  obtain ⟨bp,bv⟩ : 0≤B ∧ B≤2^v-1 := bounds v
  have dv : (2:ℤ)^v∣Q*x+A := by
    simpa [Q,A,acInitial] using crocus_div per
  have cut : (2:ℤ)^v∣(x:ℤ)-B := by
    refine ⟨((x/2^v:ℕ):ℤ),?_⟩
    have h : B+2^v*((x/2^v:ℕ):ℤ)=x := by unfold B acInitial;exact_mod_cast Nat.mod_add_div x (2^v)
    linear_combination -h
  have dvd : (2:ℤ)^v∣Q*B+A := by
    rw [show Q*B+A=Q*x+A-Q*((x:ℤ)-B) by ring]
    exact dvd_sub dv (dvd_mul_of_dvd_right cut _)
  obtain ⟨F,eq⟩ := dvd
  have pow : (0:ℤ)<2^v := by positivity
  refine ⟨A,F,ap,aq,?_,?_,eq⟩
  · apply nonneg_of_mul_nonneg_right _ pow
    rw [←eq]
    exact add_nonneg (mul_nonneg (by omega) bp) ap
  change F≤Q
  apply le_of_mul_le_mul_left _ pow
  rw [←eq]
  nlinarith only [mul_le_mul_of_nonneg_left bv (show 0≤Q by omega),aq]

theorem fg_block (per : CrocusPeriodic x a v q) (pos : 0<q)
    (wp : 1≤W) (factor : (2:ℤ)^q-1∣W) :
    ∃ A F : ℤ, 0≤A ∧ A≤W ∧ 0≤F ∧ F≤W ∧
      W*acInitial x (a+v)+2^a*A=W*acInitial x a+2^(a+v)*F := by
  have shift : CrocusPeriodic (x/2^a) 0 v q := by
    intro i hi
    rw [Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,show 0+i+a=a+i by omega,
      show 0+i+q+a=a+i+q by omega]
    exact per i hi
  have split : acInitial x (a+v)=acInitial x a+2^a*acInitial (x/2^a) v := by
    unfold acInitial
    rw [pow_add,Nat.mod_mul]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  obtain ⟨A,F,ap,aq,fp,fq,eq⟩ := fg_local shift pos
  obtain ⟨t,ht⟩ := factor
  have tp : 0≤t := by
    apply nonneg_of_mul_nonneg_right _ (show (0:ℤ)<2^q-1 from (ac_bounds x pos).1)
    rw [←ht]
    omega
  refine ⟨A*t,F*t,mul_nonneg ap tp,(mul_le_mul_of_nonneg_right aq tp).trans_eq ht.symm,
    mul_nonneg fp tp,(mul_le_mul_of_nonneg_right fq tp).trans_eq ht.symm,?_⟩
  rw [split,ht,pow_add]
  linear_combination (2:ℤ)^a*t*eq

#print axioms fg_local
#print axioms fg_block

end FiveSeedForest
