import IvyMixed

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem ivy_rectangle (nine : 9≤q) (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (legal : Ivy (f-1)) (base : 2^r=1+q*t) (bp : 0<b) (dv : q∣b*t^2)
    (wide : q≤2^R) (high : 4*R+14≤u)
    (width : 2*b≤2^m) (size : 4*(ivyWords m).card≤n) (np : 0<n)
    (room : r*n+m+7≤u) :
    ∃d : ℕ,0<d ∧ d≤n^2 ∧ q∣d*t^2 := by
  have odd := beech_odd eq (by omega)
  have fo := ivy_odd eq (by omega)
  have qp : 0<q := by omega
  have scale : q^2≤2^u := (Nat.pow_le_pow_left wide 2).trans
    (by rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega))
  have depth := alder_depth eq odd (by omega) wide (by omega)
    (by decide : 0<1) (by omega)
  let J := fun i => 2*u-r*i-m
  let C := fun i => f/2^(J i)%2^m
  have span (i : ℕ) (le : i<n) : u+7≤J i ∧ J i+m+r*i=2*u := by
    have := Nat.mul_le_mul_left r le.le
    unfold J
    omega
  have read (i : ℕ) (le : i<n) :
      ∃z : ℕ,q^3*C i≤2^m*z ∧ 2^m*z<q^3*(C i+1) ∧
        q^2+2^u+2^(J i+m)*z ≡ 0 [MOD q^3] := by
    obtain ⟨low,top⟩ := span i le
    have cap : q^2+2^u<2^(J i) := by
      have := Nat.pow_le_pow_right (by decide : 0<2) low
      rw [pow_add] at this
      have : 0<2^u := by positivity
      omega
    apply ivy_read (by positivity) cap
    have hit := alder_mod (k:=J i+m) eq odd (by decide : 0<2) (by omega) (by omega)
    rwa [ivy_poly,show 2*2-1=3 by decide] at hit
  obtain ⟨i,k,p,kp,pp,top,ab,cd⟩ := ivy_four (ivyWords m) C np
    (fun i il => ivy_block legal fo _ (by have := (span i il).1;omega)) size
  refine ⟨k*p,Nat.mul_pos kp pp,by rw [sq];exact Nat.mul_le_mul (by omega) (by omega),?_⟩
  obtain ⟨z,zl,zh,zc⟩ := read i (by omega)
  obtain ⟨x,xl,xh,xc⟩ := read (i+k) (by omega)
  obtain ⟨y,yl,yh,yc⟩ := read (i+p) (by omega)
  obtain ⟨w,wl,wh,wc⟩ := read (i+k+p) top
  have pos0 := (span i (by omega)).2
  have pos1 := (span (i+k) (by omega)).2
  have pos2 := (span (i+p) (by omega)).2
  have pos3 := (span (i+k+p) top).2
  simp only [mul_add r] at pos1 pos2 pos3
  rw [ab] at zl zh
  rw [cd] at yl yh
  simp only [mul_add,mul_one] at zh xh yh wh
  exact ivy_mixed odd base bp width dv zc (ivy_shift odd.pow zc xc (by omega))
    (ivy_shift odd.pow zc yc (by omega)) (ivy_shift odd.pow zc wc (by rw [mul_add];omega))
    (by rw [mul_add,mul_add];omega) (by rw [mul_add,mul_add];omega)

#print axioms ivy_rectangle

end FiveSeedForest
