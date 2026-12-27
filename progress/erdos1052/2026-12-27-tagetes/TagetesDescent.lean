import TagetesDouble

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {d n i j h : ℕ} {J W L s : ℤ}

theorem tgt_seq_increase (jp : 0<J) (wj : 2*J≤W) (jl : -L≤J) (n : ℕ) :
    0<sldSeq J W L n ∧ J*sldSeq J W L n≤sldSeq J W L (n+1) := by
  induction n with
  | zero =>
    change (0:ℤ)<2 ∧ J*2≤W
    omega
  | succ n ih =>
    have pos := (mul_pos jp ih.1).trans_le ih.2
    refine ⟨pos,?_⟩
    rw [sld_seq_step]
    have left := mul_le_mul_of_nonneg_right wj pos.le
    have right := mul_le_mul_of_nonneg_left ih.2 jp.le
    have tail := mul_le_mul_of_nonneg_left jl (mul_pos jp ih.1).le
    linarith only [left,right,tail]

theorem tgt_seq_nz (jp : 0<J) (wj : 2*J≤W) (sp : 1<s.natAbs)
    (eq : sldForm (2*d) s J W L=0) : sldSeq J W L d≠0 := by
  by_cases jl : -L≤J
  · exact (tgt_seq_increase jp wj jl d).1.ne'
  intro hz
  rw [tgt_form_double,hz] at eq
  have zero : J^d+s*(-L)^d=0 := by nlinarith
  have jl' : J≤ -L := by omega
  have dom : J^d≤(-L)^d := pow_le_pow_left₀ jp.le jl' d
  have pos := (pow_pos jp d).trans_le dom
  have large : J^d<(s.natAbs:ℤ)*(-L)^d :=
    dom.trans_lt (lt_mul_of_one_lt_left pos (by omega))
  rcases le_total 0 s with hs|hs
  · rw [Int.natCast_natAbs,abs_of_nonneg hs] at large
    linarith only [large,zero,pow_pos jp d]
  rw [Int.natCast_natAbs,abs_of_nonpos hs] at large
  linarith only [large,zero]

theorem tgt_even_exponent {a b : ℤ} (bp : b≠0) (val : s.natAbs=2^h)
    (eq : a^2=s*b^2) : 2∣h := by
  have rel := congrArg Int.natAbs eq
  rw [Int.natAbs_pow,Int.natAbs_mul,val,Int.natAbs_pow] at rel
  have bn : b.natAbs≠0 := (Int.natAbs_pos.mpr bp).ne'
  have an : a.natAbs≠0 := by
    intro hz
    rw [hz] at rel
    exact (show (0:ℕ)≠2^h*b.natAbs^2 by positivity) rel
  have check := congrArg (padicValNat 2) rel
  rw [sq,padicValNat.mul an an,padicValNat.mul (pow_ne_zero _ (by decide : (2:ℕ)≠0))
    (pow_ne_zero _ bn),padicValNat.prime_pow,sq,padicValNat.mul bn bn] at check
  omega

theorem tgt_halve (jp : 0<J) (wj : 2*J≤W) (hp : 0<h) (val : s.natAbs=2^h)
    (eq : sldForm (2*d) s J W L=0) :
    ∃ (k : ℕ) (z : ℤ), h=2*k ∧ z.natAbs=2^k ∧ sldForm d z J W L=0 := by
  have sp : 1<s.natAbs := by rw [val];exact one_lt_pow₀ (by decide) hp.ne'
  have nz := tgt_seq_nz jp wj sp eq
  have rel := eq
  rw [tgt_form_double,sub_eq_zero] at rel
  have sn : 0≤s := by
    by_contra! neg
    have bad := mul_neg_of_neg_of_pos neg (sq_pos_of_ne_zero nz)
    rw [←rel] at bad
    exact (sq_nonneg _).not_gt bad
  obtain ⟨k,hk⟩ := tgt_even_exponent nz val rel
  have sqr : s=((2:ℤ)^k)^2 := by
    have aux := congrArg (fun a : ℕ => (a:ℤ)) val
    rw [Int.natCast_natAbs,abs_of_nonneg sn,hk,Nat.mul_comm 2 k] at aux
    push_cast at aux
    rw [aux,pow_mul]
  rw [sqr,tgt_form_factor] at eq
  rcases mul_eq_zero.mp eq with hz|hz
  · exact ⟨k,2^k,hk,by simp [Int.natAbs_pow],hz⟩
  exact ⟨k,-(2^k),hk,by simp [Int.natAbs_pow],hz⟩

#print axioms tgt_seq_increase
#print axioms tgt_seq_nz
#print axioms tgt_even_exponent
#print axioms tgt_halve

end FiveSeedForest
