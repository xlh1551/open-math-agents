import XylopiaPrecision

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def yp_poly (n x : ℤ) : ℤ :=
  6+6*n*x+3*n*(n-1)*x^2+n*(n-1)*(n-2)*x^3

def yp_diff (n L H T : ℤ) : ℤ :=
  6*n^3*(T-1)+6*n^2*L*H+L*(4*L-n)*(4*L-2*n)*H^3-3*n*L*(3*L-n)*H^2

def yp_mul (n L p X Y : ℤ) : ℤ :=
  let r₀ := 12*n^2*L
  let r₁ := 6*n*L*((L-n)*n*X-(3*L-n)*Y)
  let r₂ := 4*L*(2*L-n)*(4*L-n)*Y^2-2*L*n*(L-n)*(7*L-2*n)*X*Y+
    L*n^2*(L-n)*(2*L-n-3)*X^2
  r₀+p*r₁+p^2*r₂

theorem yp_ident (n L p X Y T : ℤ) :
    ∃ W : ℤ, 12*yp_diff n L (p*Y) T =
      12*n^3*(6*T-yp_poly L (p*X))+
      yp_mul n L p X Y*(yp_poly n (p*X)-6+p*Y*yp_poly L (p*X))-p^4*W := by
  let r₁ := 6*n*L*((L-n)*n*X-(3*L-n)*Y)
  let r₂ := 4*L*(2*L-n)*(4*L-n)*Y^2-2*L*n*(L-n)*(7*L-2*n)*X*Y+
    L*n^2*(L-n)*(2*L-n-3)*X^2
  let d₂ := 3*n*(n-1)*X^2+6*L*X*Y
  let d₃ := n*(n-1)*(n-2)*X^3+3*L*(L-1)*Y*X^2
  let d₄ := L*(L-1)*(L-2)*Y*X^3
  refine ⟨yp_mul n L p X Y*d₄+(r₁+p*r₂)*d₃+r₂*d₂,?_⟩
  dsimp only [yp_diff,yp_mul,yp_poly,r₁,r₂,d₂,d₃,d₄]
  ring

theorem yp_third {x p : ℤ} (xp : p∣x) (n : ℕ) :
    6*(1+x)^n ≡ 6+6*n*x+3*n*((n:ℤ)-1)*x^2+n*((n:ℤ)-1)*((n:ℤ)-2)*x^3 [ZMOD p^4] := by
  have vanish : x^4 ≡ 0 [ZMOD p^4] := Int.modEq_zero_iff_dvd.mpr (pow_dvd_pow_of_dvd xp 4)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (1+x) n,←mul_assoc]
    refine (ih.mul_right _).trans ?_
    push_cast
    have step := (vanish.mul_left ((n:ℤ)*((n:ℤ)-1)*((n:ℤ)-2))).add_left
      (6+6*((n:ℤ)+1)*x+3*((n:ℤ)+1)*((n:ℤ)+1-1)*x^2+((n:ℤ)+1)*((n:ℤ)+1-1)*((n:ℤ)+1-2)*x^3)
    rw [mul_zero,add_zero] at step
    refine Int.ModEq.trans ?_ step
    apply congrArg (fun z => z % (p^4))
    ring

theorem yp_reduce {x p H T : ℤ} (xp : p∣x) (hp : p∣H)
    (rev : (1+x)^N+H*T ≡ 1 [ZMOD p^4])
    (value : T ≡ (1+x)^L [ZMOD p^4]) :
    12*yp_diff N L H T ≡ 0 [ZMOD p^4] := by
  have e : 6*T ≡ yp_poly L x [ZMOD p^4] :=
    (value.mul_left 6).trans (yp_third xp L)
  have f : yp_poly N x ≡ 6*(1+x)^N [ZMOD p^4] := (yp_third xp N).symm
  have d : yp_poly N x-6+H*yp_poly L x ≡ 0 [ZMOD p^4] := by
    refine ((f.sub_right 6).add (e.symm.mul_left H)).trans ?_
    rw [show 6*(1+x)^N-6+H*(6*T)=6*((1+x)^N+H*T-1) by ring]
    simpa only [sub_self,mul_zero] using (rev.sub_right 1).mul_left 6
  have diff : 6*T-yp_poly L x ≡ 0 [ZMOD p^4] := by
    simpa only [sub_self] using e.sub_right (yp_poly L x)
  obtain ⟨X,rfl⟩ := xp
  obtain ⟨Y,rfl⟩ := hp
  obtain ⟨W,eq⟩ := yp_ident N L p X Y T
  rw [eq]
  have zero : p^4*W ≡ 0 [ZMOD p^4] := Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  simpa only [mul_zero,add_zero,sub_zero] using
    (((diff.mul_left (12*(N:ℤ)^3)).add (d.mul_left (yp_mul N L p X Y))).sub zero)

#print axioms yp_ident
#print axioms yp_third
#print axioms yp_reduce

end FiveSeedForest
