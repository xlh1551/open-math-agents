import AgeratumConsecutive
import Mathlib.FieldTheory.Finite.Basic

open Finset
open scoped Nat BigOperators Classical Polynomial
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {p b : ℕ}

def agsNorm (X Y : ℕ) : ℕ := (8*X)^2+(8*X)*(8*Y+1)+(8*Y+1)^2

theorem ags_mod_eight (X Y : ℕ) : agsNorm X Y%8=1 := by
  have eq : agsNorm X Y=8*(8*X^2+X*(8*Y+1)+8*Y^2+2*Y)+1 := by
    unfold agsNorm
    ring
  rw [eq]
  omega

open Polynomial in
set_option backward.isDefEq.respectTransparency false in
theorem ags_form (pp : p.Prime) (big : 3<p) (r : ZMod p) (nz : r≠0) :
    ∃ u v : ZMod p, v≠0 ∧ u^2+u*v+v^2=r := by
  let : Fact p.Prime := ⟨pp⟩
  have two : (2:ZMod p)≠0 := by
    have h : ((2:ℕ):ZMod p)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    simpa using h
  have three : (3:ZMod p)≠0 := by
    have h : ((3:ℕ):ZMod p)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) big)
    simpa using h
  let f : (ZMod p)[X] := X^2-C r
  let g : (ZMod p)[X] := C 3*X^2
  have odd := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
  obtain ⟨a,b,eq⟩ : ∃ a b, f.eval a + g.eval b=0 :=
    @FiniteField.exists_root_sum_quadratic _ _ _ _ f g
      (degree_X_pow_sub_C (by decide) _) (degree_C_mul_X_pow 2 three)
      (by rw [ZMod.card,odd])
  simp only [f,g,eval_sub,eval_mul,eval_pow,eval_X,eval_C] at eq
  by_cases z : b=0
  · rw [z] at eq
    have good : a^2=r := by linear_combination eq
    have ne : a≠0 := by
      intro h
      rw [h] at good
      exact nz (by simpa using good.symm)
    exact ⟨0,a,ne,by simpa using good⟩
  exact ⟨a-b,2*b,mul_ne_zero two z,by linear_combination eq⟩

theorem ags_local (pp : p.Prime) (bp : 0<b) (lt : b<p) (small : p≤3 → b=1) :
    ∃ X Y : ℕ, agsNorm X Y ≡ b [MOD p] ∧ ¬p∣8*Y+1 := by
  by_cases tiny : p≤3
  · refine ⟨0,0,?_,?_⟩
    · rw [small tiny]
      exact Nat.ModEq.refl _
    simpa using pp.not_dvd_one
  let : Fact p.Prime := ⟨pp⟩
  have nz : (b:ZMod p)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp
    (Nat.not_dvd_of_pos_of_lt bp lt)
  obtain ⟨u,v,nv,eq⟩ := ags_form pp (by omega) b nz
  have two : (2:ZMod p)≠0 := by
    have h : ((2:ℕ):ZMod p)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    simpa using h
  have eight : (8:ZMod p)≠0 := by
    rw [show (8:ZMod p)=2^3 by norm_num]
    exact pow_ne_zero _ two
  let i := u/8
  let j := (v-1)/8
  have hi : (8:ZMod p)*i=u := by unfold i;field_simp
  have hj : (8:ZMod p)*j+1=v := by
    rw [show (8:ZMod p)*j=v-1 by unfold j;field_simp,sub_add_cancel]
  refine ⟨i.val,j.val,?_,?_⟩
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [agsNorm,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      Nat.cast_one,ZMod.natCast_zmod_val,hi,hj] using eq
  intro dv
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  apply nv
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
    ZMod.natCast_zmod_val,hj] using zero

#print axioms ags_mod_eight
#print axioms ags_form
#print axioms ags_local

end FiveSeedForest
