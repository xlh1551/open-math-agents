import UnciniaScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem vn_linear {x p : ℤ} (xx : x^2 ≡ 0 [ZMOD p]) (n : ℕ) :
    (1+x)^n ≡ 1+n*x [ZMOD p] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    refine (ih.mul_right _).trans ?_
    push_cast
    rw [show (1+(n:ℤ)*x)*(1+x)=1+(n+1)*x+n*x^2 by ring]
    simpa only [mul_zero,add_zero] using (xx.mul_left n).add_left (1+((n:ℤ)+1)*x)

theorem vn_pair {x p a b d : ℤ} (xx : x^2 ≡ 0 [ZMOD p])
    (rev : a+d ≡ 0 [ZMOD p]) (lin : d ≡ 1+x [ZMOD p])
    (link : 1+a*b ≡ 0 [ZMOD p]) :
    a ≡ -1-x [ZMOD p] ∧ b ≡ 1-x [ZMOD p] := by
  have minus : a ≡ -1-x [ZMOD p] := by
    apply Int.ModEq.add_right_cancel lin
    rw [show -1-x+(1+x)=0 by ring]
    exact rev
  have aux : (1-x)*(1+a*b) ≡ 1-x-b [ZMOD p] := by
    refine (((minus.mul_right b).add_left 1).mul_left _).trans ?_
    rw [show (1-x)*(1+(-1-x)*b)=1-x-b+x^2*b by ring]
    simpa only [zero_mul,add_zero] using (xx.mul_right b).add_left (1-x-b)
  have diff := aux.symm.trans (link.mul_left (1-x))
  rw [mul_zero] at diff
  refine ⟨minus,Int.ModEq.symm ?_⟩
  simpa only [sub_add_cancel,zero_add] using diff.add_right b

theorem vn_eliminate {x p Z a b n σ : ℤ} (sign : σ= -1 ∨ σ=1)
    (xx : x^2 ≡ 0 [ZMOD p]) (xz : x*Z ≡ 0 [ZMOD p])
    (aa : a ≡ σ-n*x [ZMOD p]) (bb : b ≡ -σ-n*x [ZMOD p])
    (norm : (1+x)*(Z*a^2+b^2) ≡ 1 [ZMOD p]) :
    (2*n+σ)*(a-σ) ≡ σ*n*Z [ZMOD p] := by
  have expr := (((aa.pow 2).mul_left Z).add (bb.pow 2)).mul_left (1+x)
  have expand :
      (1+x)*(Z*a^2+b^2) ≡ 1+(Z+(1+2*σ*n)*x) [ZMOD p] := by
    refine expr.trans ?_
    have aux := (xx.mul_right (n^2*(1+x)*(1+Z)+2*σ*n)).add
      (xz.mul_right (1-2*σ*n*(1+x)))
    rw [zero_mul,zero_mul,zero_add] at aux
    have h := aux.add_left (1+(Z+(1+2*σ*n)*x))
    rw [add_zero] at h
    refine Int.ModEq.trans ?_ h
    rcases sign with rfl|rfl <;> apply congrArg (fun z => z % p) <;> ring
  have coef : Z+(1+2*σ*n)*x ≡ 0 [ZMOD p] := by
    apply Int.ModEq.add_left_cancel' 1
    rw [add_zero]
    exact expand.symm.trans norm
  have h := (coef.mul_left (-σ*n)).add_left (σ*n*Z)
  rw [mul_zero,add_zero] at h
  refine (((aa.sub_right σ).mul_left (2*n+σ)).trans ?_).trans h
  rcases sign with rfl|rfl <;> apply congrArg (fun z => z % p) <;> ring

theorem vn_formula (R : TrBad e d u g k q N w r m A C a b T l s)
    (mid : u≤3*m+2) (prec : i=min (2*l) m) :
    ((2*N-1)*(a+1)+N*2^l ≡ 0 [MOD 2^i]) ∨
      (w+m=u ∧ (2*N+1)*(a-1) ≡ N*2^l [MOD 2^i]) := by
  let x := (d:ℤ)-1
  have eq : 1+x=(d:ℤ) := by unfold x;ring
  have half := R.term.half
  have im : i≤m := by omega
  have il : i≤l+l := by omega
  have dp := R.sweet.lower.big
  have ord := (dog_order_iff dp l).mpr R.order.le
  have dv : (2:ℤ)^l∣x := by
    have aux := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr ord.symm)
    push_cast at aux
    exact aux
  have xx : x^2 ≡ 0 [ZMOD (2:ℤ)^i] := by
    apply Int.modEq_zero_iff_dvd.mpr
    apply (pow_dvd_pow (2:ℤ) il).trans
    rw [pow_add,pow_two]
    exact mul_dvd_mul dv dv
  have xz : x*2^l ≡ 0 [ZMOD (2:ℤ)^i] := by
    apply Int.modEq_zero_iff_dvd.mpr
    apply (pow_dvd_pow (2:ℤ) il).trans
    rw [pow_add]
    exact mul_dvd_mul dv (dvd_refl _)
  have nn : ((N:ℤ)*x)^2 ≡ 0 [ZMOD (2:ℤ)^i] := by
    rw [mul_pow]
    simpa only [mul_zero] using xx.mul_left ((N:ℤ)^2)
  have lin := vn_linear xx N
  rw [eq] at lin
  have link : 1+(a:ℤ)*b ≡ 0 [ZMOD (2:ℤ)^i] := by
    have dv : 2^i∣1+a*b := by
      rw [R.term.raw.link]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 im) _
    exact Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast dv)
  have norm : (1+x)*(2^l*(a:ℤ)^2+(b:ℤ)^2) ≡ 1 [ZMOD (2:ℤ)^i] := by
    have nq := R.term.raw.norm
    rw [un_one R mid,mul_one,show u-2*m=l by have := un_value R mid;omega] at nq
    have aux := (iris_inverse R.sweet.lower).of_dvd (pow_dvd_pow 2 (show i≤u by omega))
    rw [mul_comm q,nq] at aux
    rw [eq]
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
      Int.natCast_modEq_iff.mpr aux
  have np := (un_scale R mid).2.2.2.1
  have ap := R.term.raw.ap
  rcases R.term.side with ⟨hw,_,rev⟩|⟨hw,_,rev⟩
  · have cut := (pow_dvd_pow 2 (show i≤w by omega)).trans rev
    have rev' : (a:ℤ)+d^N ≡ 0 [ZMOD (2:ℤ)^i] :=
      Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast cut)
    obtain ⟨aa,bb⟩ := vn_pair nn rev' lin link
    have out := vn_eliminate (σ:= -1) (.inl rfl) xx xz aa (by simpa using bb) norm
    have last := out.add_right ((N:ℤ)*2^l)
    rw [show (-1:ℤ)*N*2^l+N*2^l=0 by ring] at last
    left
    apply Int.natCast_modEq_iff.mp
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 1≤2*N)]
    push_cast
    simpa only [sub_eq_add_neg,neg_neg] using last
  have cut := (pow_dvd_pow 2 (show i≤w by omega)).trans rev
  have rev' : (b:ℤ)+d^N ≡ 0 [ZMOD (2:ℤ)^i] :=
    Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast cut)
  rw [mul_comm (a:ℤ)] at link
  obtain ⟨bb,aa⟩ := vn_pair nn rev' lin link
  have out := vn_eliminate (σ:=1) (.inr rfl) xx xz aa bb norm
  right
  refine ⟨hw,Int.natCast_modEq_iff.mp ?_⟩
  rw [Nat.cast_mul,Nat.cast_sub (show 1≤a by omega)]
  push_cast
  simpa only [one_mul] using out

theorem vn_central (R : TrBad e d u g k q N w r m A C a b T l s) :
    3*m+3≤u := by
  by_contra! no
  have mid : u≤3*m+2 := by omega
  obtain ⟨_,fit,fit',np,big⟩ := un_scale R mid
  have zp : 0<2^l := by positivity
  have ap := R.term.raw.ap
  rcases vn_formula R mid rfl with left|⟨side,right⟩
  · have room := un_room fit fit' big R.term.xa (show 2*N-1≤3*N by omega)
    have non := Nat.mul_pos np zp
    have eq := Nat.ModEq.eq_of_lt_of_lt left room (by positivity)
    omega
  have room := un_room fit fit' big R.term.xa (show 2*N+1≤3*N by omega)
  have le := Nat.mul_le_mul_left (2*N+1) (show a-1≤a+1 by omega)
  have eq := Nat.ModEq.eq_of_lt_of_lt right (by omega) (by omega)
  have val := (dog_order_iff R.sweet.lower.big l).mpr R.order.le
  have lm := (un_center R mid).1
  have half := (tr_base R).2.2.2.2.2
  rcases sd_signs R.term lm.le val with ⟨h,_,_⟩|⟨_,_,dv⟩
  · omega
  have pos : 0<a-1 := by
    by_contra! n
    rw [show a-1=0 by omega,mul_zero] at eq
    exact (Nat.mul_pos np zp).ne' eq.symm
  have lower := Nat.le_of_dvd pos dv
  nlinarith only [eq,Nat.mul_le_mul_left (2*N+1) lower,zp,Nat.zero_le (N*2^l)]

#print axioms vn_linear
#print axioms vn_pair
#print axioms vn_eliminate
#print axioms vn_formula
#print axioms vn_central

end FiveSeedForest
