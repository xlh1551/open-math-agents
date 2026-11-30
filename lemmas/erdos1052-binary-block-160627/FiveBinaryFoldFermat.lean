import FiveBinaryFoldKernel
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
namespace FiveBinaryFold
set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem step_spec {p x m : ℕ} (hx : x≤2^p) (div : m∣2^p+1) :
    step p x ≤ 2^p ∧ ((step p x:ℕ):ZMod m)=(x:ZMod m)^2 := by
  let B:=2^p
  let z:=x*x
  let h:=z/B
  let l:=z%B
  have bp : 0<B := Nat.two_pow_pos _
  have decomp : l+B*h=z := Nat.mod_add_div _ _
  have low : l<B := Nat.mod_lt _ bp
  have high : h≤B := by
    have up : z/B≤(B*B)/B := Nat.div_le_div_right (Nat.mul_le_mul hx hx)
    exact up.trans_eq (Nat.mul_div_cancel _ bp)
  have code : step p x=if h≤l then l-h else B+1-(h-l) := by
    simp only [step,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul]
    have split : z-h*B=l := by rw [Nat.mul_comm h B];omega
    change (if h≤z-h*B then z-h*B-h else B+1-(h-(z-h*B)))=_
    rw [split]
  have neg : (B:ZMod m)=-1 := by
    have cast:((B+1:ℕ):ZMod m)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr div
    push_cast at cast
    linear_combination cast
  have zcast : (x:ZMod m)^2=(l:ZMod m)-(h:ZMod m) := by
    have a:=congrArg (fun v:ℕ => (v:ZMod m)) decomp
    dsimp only [z] at a
    push_cast at a
    rw [neg] at a
    linear_combination -a
  rw [code,zcast]
  by_cases le : h≤l
  · rw [if_pos le]
    exact ⟨(Nat.sub_le l h).trans low.le,Nat.cast_sub le⟩
  · rw [if_neg le]
    refine ⟨(show B+1-(h-l)≤B by omega),?_⟩
    rw [Nat.cast_sub (by omega : h-l≤B+1),Nat.cast_sub (by omega : l≤h),Nat.cast_add,Nat.cast_one,neg]
    ring

theorem run_spec {p m x : ℕ} (div : m∣2^p+1) (t : ℕ) (hx : x≤2^p) :
    run p t x≤2^p ∧ ((run p t x:ℕ):ZMod m)=(x:ZMod m)^(2^t) := by
  induction t generalizing x with
  | zero => simp [run,hx]
  | succ t ih =>
    obtain ⟨bound,eq⟩:=step_spec hx div
    obtain ⟨fin,pow⟩:=ih bound
    exact ⟨fin,by rw [run,pow,eq,←pow_mul,pow_succ 2 t,Nat.mul_comm 2]⟩

/-- The endpoint is enough to disprove primality of a candidate cofactor.
Fermat’s identity is applied after multiplying both exponents by one more base factor. -/
theorem cofactor_composite {p q R y : ℕ} (factor : 3*q*R=2^p+1) (base : 3≤2^p)
    (endpt : run p p 3=y) (different : ((3*y:ℕ):ZMod R) ≠ (3:ZMod R)^(3*q)) : ¬R.Prime := by
  intro prime
  let _ : Fact R.Prime := ⟨prime⟩
  have dv : R∣2^p+1 := factor ▸ dvd_mul_left R (3*q)
  have cert := (run_spec (x:=3) dv p base).2
  rw [endpt] at cert
  norm_num1 at cert
  apply different
  push_cast
  rw [cert,mul_comm,←pow_succ,←factor,Nat.mul_comm (3*q) R,pow_mul]
  have frob : (3:ZMod R)^R=3 := ZMod.pow_card _
  rw [frob]
theorem cofactor_composite_of_remainders {p q R y : ℕ} (factor : 3*q*R=2^p+1) (base : 3≤2^p)
    (endpt : run p p 3=y) (different : (3*y)%R≠((3:ℕ)^(3*q))%R) : ¬R.Prime := by
  apply cofactor_composite factor base endpt
  intro eq
  apply different
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using eq
end FiveBinaryFold
#print axioms FiveBinaryFold.cofactor_composite_of_remainders
#print axioms FiveBinaryFold.cofactor_composite
