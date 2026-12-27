import TracheliumAll

-- Earlier proofs that are absent from the selected imports.
-- Each name in this selection has the uroPrior_ prefix to allow full imports.

section
-- kalmia/KalmiaSigns.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem uroPrior_kalmia_minus (op : Odd p) (orr : Odd r) (fac : e=p*r)
    (sign : 2^(p/2)+1 ≡ 0 [MOD L]) :
    2^(e/2)+2^(r/2) ≡ 0 [MOD L] ∧ 2^e ≡ 2^r [MOD L] := by
  have odd := Nat.odd_iff.mp (show Odd e by rw [fac];exact op.mul orr)
  have rr := Nat.odd_iff.mp orr
  have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr sign
  push_cast at eq
  have hm : (2:ZMod L)^(e/2) = -2^(r/2) := by
    rw [hlsPrior_kalmia_half op orr fac,pow_add,pow_mul,eq_neg_of_add_eq_zero_left eq,
      orr.neg_pow,one_pow,neg_one_mul]
  constructor
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    rw [hm,neg_add_cancel]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  conv_lhs => rw [show e=e/2*2+1 by omega,pow_succ,pow_mul,hm,neg_sq]
  rw [←pow_mul,←pow_succ,show r/2*2+1=r by omega]

#print axioms uroPrior_kalmia_minus

end FiveSeedForest
end

section
-- kalmia/KalmiaPair.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem uroPrior_kalmia_neg (H : KalmiaSide e d j h u q C)
    (op : Odd p) (orr : Odd r) (fac : e=p*r)
    (dm : d ≡ 1 [MOD L]) (sign : 2^(p/2)+1 ≡ 0 [MOD L]) :
    q ≡ 1+2^u+2^r*C+2^(r/2+(u+3)/2) [MOD L] := by
  have odd : Odd e := by rw [fac];exact op.mul orr
  obtain ⟨half,pow⟩ := uroPrior_kalmia_minus op orr fac sign
  have mid := (kalmia_partner H odd dm).trans ((pow.mul_right C).add_left _)
  have left := (half.mul_right (2^((u+3)/2))).add_right q
  rw [add_mul,zero_mul,zero_add,add_right_comm] at left
  rw [pow_add]
  exact left.symm.trans (mid.add_right _)

#print axioms uroPrior_kalmia_neg

end FiveSeedForest
end

section
-- kalmia/KalmiaWindow.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem uroPrior_kalmia_mod8 (rr : 7≤r) (eight : q ≡ 1+2^u [MOD 8]) :
    2^(r/2+(u+3)/2)+q ≡ 1+2^u+2^r*C [MOD 8] ∧
    q ≡ 1+2^u+2^r*C+2^(r/2+(u+3)/2) [MOD 8] := by
  have pw (k : ℕ) (le : 3≤k) : 2^k ≡ 0 [MOD 8] :=
    Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 le)
  have z := pw (r/2+(u+3)/2) (by omega)
  have w := (pw r (by omega)).mul_right C
  rw [zero_mul] at w
  have right := w.add_left (1+2^u)
  rw [add_zero] at right
  have base := eight.trans right.symm
  exact ⟨by simpa using (z.add base),by simpa using (base.add z.symm)⟩

#print axioms uroPrior_kalmia_mod8

end FiveSeedForest
end

section
-- kalmia/KalmiaThree.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem uroPrior_kalmia_three (k : ℕ) (hit : 2^k+x ≡ y [MOD 3])
    (opp : x ≡ y+2^k [MOD 3]) : False := by
  have prod := ((opp.add_left (2^k)).symm.trans hit)
  rw [add_comm y,←add_assoc,←two_mul,←pow_succ'] at prod
  have z : 2^(k+1) ≡ 0 [MOD 3] :=
    Nat.ModEq.add_right_cancel' y (by simpa using prod)
  exact (show ¬3∣2 by decide) (Nat.prime_three.dvd_of_dvd_pow
    (Nat.modEq_zero_iff_dvd.mp z))

theorem uroPrior_kalmia_match (H : KalmiaSide e d j h u q C) (op : Odd p) (orr : Odd r)
    (fac : e=p*r) (dm : d ≡ 1 [MOD 3]) :
    (2^(r/2+(u+3)/2)+q=1+2^u+2^r*C → p%4=1) ∧
    (q=1+2^u+2^r*C+2^(r/2+(u+3)/2) → p%4=3) := by
  have := Nat.odd_iff.mp op
  constructor
  · intro eq
    by_contra ne
    have neg := uroPrior_kalmia_neg H op orr fac dm (istPrior_jade_three (e:=p) (by omega))
    exact uroPrior_kalmia_three _ (by rw [eq]) neg
  intro eq
  by_contra ne
  have sign : 2^(p/2) ≡ 1 [MOD 3] := by
    rw [show p/2=2*(p/4) by omega,pow_mul]
    simpa only [one_pow] using (show 2^2 ≡ 1 [MOD 3] by decide).pow (p/4)
  exact uroPrior_kalmia_three _ (hlsPrior_kalmia_pos H op orr fac dm sign) (by rw [eq])

#print axioms uroPrior_kalmia_three
#print axioms uroPrior_kalmia_match

end FiveSeedForest
end

section
-- kalmia/KalmiaExact.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def uroPrior_KalmiaExact (p r u q C : ℕ) : Prop :=
  (p%8=1 ∧ 2^(r/2+(u+3)/2)+q=1+2^u+2^r*C) ∨
  (p%8=3 ∧ q=1+2^u+2^r*C+2^(r/2+(u+3)/2))


end FiveSeedForest
end

section
-- kalmia/KalmiaFactor.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem uroPrior_kalmia_factor (res : e%6=1) (five : ¬5∣e) (fac : e=p*r) (proper : 1<r) :
    7≤r := by
  have od : Odd e := Nat.odd_iff.mpr (by omega)
  have orr := Nat.odd_iff.mp (Nat.odd_mul.mp (show Odd (p*r) from fac ▸ od)).2
  have ne3 : r≠3 := by
    intro eq
    rw [eq] at fac;omega
  have ne5 : r≠5 := by
    intro eq
    rw [eq] at fac;omega
  omega

#print axioms uroPrior_kalmia_factor

end FiveSeedForest
end

section
-- lantana/LantanaSquare.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem uroPrior_lantana_square (mp : 0<M)
    (zle : Z≤Y) (yle : Y≤X) (base : N+Y=2*X)
    (err : C+q*D<Y*Z)
    (eq : M*D^2+(C+q*D)=M*(N^2+4*X*Z)) (cp : 0<C) :
    N+Z<D ∧ D<N+2*Z := by
  have first : (N+Z)^2+Y*Z≤N^2+4*X*Z := by
    nlinarith only [congrArg (· * Z) base,Nat.mul_le_mul_right Z zle]
  have second : N^2+4*X*Z≤(N+2*Z)^2 := by
    nlinarith only [congrArg (· * Z) base,Nat.zero_le (Z^2),
      Nat.mul_le_mul_right Z (show X≤N by omega)]
  constructor
  · by_contra! le
    have a := Nat.mul_le_mul_left M ((Nat.add_le_add_right (Nat.pow_le_pow_left le 2) (Y*Z)).trans first)
    rw [mul_add M (D^2)] at a
    have b := Nat.mul_le_mul_right (Y*Z) mp
    omega
  by_contra! le
  have a := Nat.mul_le_mul_left M (second.trans (Nat.pow_le_pow_left le 2))
  omega

#print axioms uroPrior_lantana_square

end FiveSeedForest
end

section
-- lantana/LantanaError.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem uroPrior_lantana_error (xp : 0<X) (dhi : D<2*X) (cle : C≤X)
    (base : V*Y=2*X) (tiny : (2*q+1)*V<Z) : C+q*D<Y*Z := by
  have yp : 0<Y := by
    by_contra! no
    rw [show Y=0 by omega,mul_zero] at base
    omega
  have a : C+q*D≤(2*q+1)*X := by
    nlinarith only [cle,Nat.mul_le_mul_left q dhi.le]
  have b := Nat.mul_lt_mul_of_pos_left tiny yp
  rw [mul_left_comm Y, mul_comm Y V,base] at b
  exact a.trans_lt ((Nat.mul_le_mul_left (2*q+1) (show X≤2*X by omega)).trans_lt b)

theorem uroPrior_lantana_transfer (xp : 0<X) (ax : M*X^2=A*2^k)
    (mid : q*X^2=C*X^2+2^k*N^2) (endz : 4*2^k*Z=C*X) :
    A*q=M*(N^2+4*X*Z) := by
  apply mul_right_cancel₀ (show X^2≠0 by positivity)
  calc
    A*q*X^2 = A*(C*X^2+2^k*N^2) := by rw [mul_assoc,mid]
    _ = A*(C*X)*X+A*2^k*N^2 := by ring
    _ = A*(4*2^k*Z)*X+A*2^k*N^2 := by rw [endz]
    _ = A*2^k*(N^2+4*X*Z) := by ring
    _ = M*(N^2+4*X*Z)*X^2 := by rw [←ax];ring

#print axioms uroPrior_lantana_error
#print axioms uroPrior_lantana_transfer

end FiveSeedForest
end

section
-- lantana/LantanaHigh.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem uroPrior_lantana_high (legal : Ivy (d-1)) (dp : 0<d) (sum : d+D=2^j)
    (room : a<j) (start : 1≤v) (stop : v<b) (endbit : b≤a)
    (shape : k+2=m+2*v) (bnd : b≤k+2) (cc : C=2^(k+2-b))
    (form : q=C+2^m*(2^v-1)^2)
    (mp : 0<M) (scale : M*(2^a)^2=2^j*2^k)
    (eq : 2^j*q=M*D^2+(C+q*D)) (dhi : D<2*2^a)
    (cle : C≤2^a) (tiny : (2*q+1)*2^v<2^(a-b)) : (b-v)%4=0 := by
  let Y := 2^(a+1-v)
  let Z := 2^(a-b)
  let N := Y*(2^v-1)
  have cp : 0<C := by rw [cc];positivity
  have base : 2^v*Y=2*2^a := by
    unfold Y
    rw [←pow_add,Nat.add_sub_of_le (show v≤a+1 by omega),pow_succ']
  have base' : N+Y=2*2^a := by
    unfold N
    rw [←base,mul_comm (2^v),←mul_add_one,Nat.sub_add_cancel (show 1≤2^v from (show 0<2^v by positivity))]
  have mid : q*(2^a)^2=C*(2^a)^2+2^k*N^2 := by
    have id : 2^m*(2^a)^2=2^k*Y^2 := by
      unfold Y
      rw [←pow_mul,←pow_mul,←pow_add,←pow_add]
      congr 1
      omega
    rw [form,add_mul,mul_right_comm (2^m),id]
    unfold N
    ring
  have endz : 4*2^k*Z=C*2^a := by
    unfold Z
    rw [cc,show (4:ℕ)=2^2 by decide,←pow_add,←pow_add,←pow_add]
    congr 1
    omega
  have id := uroPrior_lantana_transfer (by positivity) scale mid endz
  have zle : Z≤Y := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have yle : Y≤2^a := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have err := uroPrior_lantana_error (by positivity) dhi cle base tiny
  obtain ⟨lt,gt⟩ := uroPrior_lantana_square mp zle yle base' err (eq.symm.trans id) cp
  apply hlsPrior_lantana_gap legal dp sum room start stop.le endbit
  · change 2*2^a+Z≤D+Y;omega
  change D+Y<2*2^a+2*Z;omega

#print axioms uroPrior_lantana_high

end FiveSeedForest
end

section
-- lantana/LantanaShift.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem uroPrior_lantana_shift (H : LantanaBand d j a D k q)
    (form : q=1+2^m*(2^v+1)^2) (scale : k=m+2*v)
    (vp : 1≤v) (va : v≤a) : v%4=1 := by
  have pw : 2^k=2^m*(2^v)^2 := by rw [scale,mul_comm 2 v,pow_add,pow_mul]
  have lo := H.above
  have hi := H.below
  rw [form,pw] at lo hi
  have lower : 2^v*2^a+2^a≤2^v*D := by
    by_contra! no
    have comp := Nat.mul_le_mul_left (2^m) (Nat.pow_le_pow_left no.le 2)
    nlinarith only [comp,lo]
  have upper : 2^v*D<2^v*2^a+2*2^a := by
    by_contra! no
    have comp := Nat.mul_le_mul_left (2^m) (Nat.pow_le_pow_left no 2)
    have less : 1+2^m*(2^v+1)^2≤2^m*(2^v+2)^2 := by
      nlinarith only [show 1≤2^m from (show 0<2^m by positivity),Nat.zero_le (2^m*2^v)]
    nlinarith only [comp,hi,Nat.mul_le_mul_right ((2^a)^2) less]
  exact hlsPrior_lantana_parent H.legal H.pos H.sum H.room vp va lower upper

#print axioms uroPrior_lantana_shift

end FiveSeedForest
end

section
-- lantana/LantanaPower.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure uroPrior_LantanaPower (t m v b C : ℕ) : Prop where
  total : t=m+2*v
  big : 7≤b
  bt : b≤t
  odd : b%2=1
  cc : C=2^(t-b)
  side : m=0 ∨ b=t

theorem uroPrior_lantana_pow (P : uroPrior_LantanaPower t m v b C) :
    0<C ∧ 128*C≤2^t ∧ 2^t=2^m*(2^v)^2 := by
  have big := P.big
  have bt := P.bt
  rw [P.cc]
  refine ⟨by positivity,?_,?_⟩
  · rw [show (128:ℕ)=2^7 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [P.total,mul_comm 2 v,pow_add,pow_mul]

theorem uroPrior_lantana_plus (P : uroPrior_LantanaPower t m v b C) (shape : q=C+2^m*(2^v-1)^2)
    (vp : 1≤v) :
    2^t<4*q ∧ 128*q≤129*2^t ∧ (2≤v → 2^t<2*q) ∧
    (3≤v → 3*2^t+4≤4*q) ∧ (v=1 → 32*q≤9*2^t) := by
  obtain ⟨cp,cl,pw⟩ := uroPrior_lantana_pow P
  have v2 : 2≤2^v := Nat.pow_le_pow_right (by decide : 0<2) vp
  have low := Nat.pow_le_pow_left (show 2^v≤(2^v-1)*2 by omega) 2
  have high := Nat.pow_le_pow_left (show 2^v-1≤2^v by omega) 2
  refine ⟨?_,?_,?_,?_,?_⟩
  · nlinarith only [shape,cp,pw,Nat.mul_le_mul_left (2^m) low]
  · nlinarith only [shape,cl,pw,Nat.mul_le_mul_left (2^m) high]
  · intro le
    have four : 4≤2^v := Nat.pow_le_pow_right (by decide : 0<2) le
    have cmp := Nat.pow_le_pow_left (show 3*2^v≤4*(2^v-1) by omega) 2
    nlinarith only [shape,cp,pw,Nat.mul_le_mul_left (2^m) cmp,Nat.zero_le (2^t)]
  · intro le
    have eight : 8≤2^v := Nat.pow_le_pow_right (by decide : 0<2) le
    have cmp := Nat.pow_le_pow_left (show 7*2^v≤8*(2^v-1) by omega) 2
    nlinarith only [shape,cp,pw,Nat.mul_le_mul_left (2^m) cmp,Nat.zero_le (2^t)]
  intro eq
  rw [eq] at pw shape
  omega

#print axioms uroPrior_lantana_pow
#print axioms uroPrior_lantana_plus

end FiveSeedForest
end

section
-- lantana/LantanaCutoff.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem uroPrior_lantana_cutoff (P : uroPrior_LantanaPower t m v b C) (shape : q=C+2^m*(2^v-1)^2)
    (vp : 1≤v) :
    (2^t<q → b<v ∧ m=0) ∧ (q≤2^t → v≤b) := by
  obtain ⟨_,_,pw⟩ := uroPrior_lantana_pow P
  have add : 2^v-1+1=2^v := Nat.sub_add_cancel (show 1≤2^v from (show 0<2^v by positivity))
  have eq : q+2*2^(m+v)=C+2^t+2^m := by
    have sq : (2^v-1)^2+2*2^v=(2^v)^2+1 := by
      nlinarith only [congrArg (· ^ 2) add,add]
    rw [pow_add]
    nlinarith only [shape,pw,congrArg (2^m*·) sq]
  have total := P.total
  have bt := P.bt
  have lt : 2^m≤2^(m+v) := Nat.pow_le_pow_right (by decide) (by omega)
  have mp : 0<2^m := by positivity
  rw [P.cc] at eq
  constructor
  · intro gt
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      (show 2^(m+v)<2^(t-b) by omega)
    have := P.side
    omega
  intro le
  have cmp : 2^(t-b)<2^(m+v+1) := by rw [pow_succ'];omega
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp cmp
  omega

#print axioms uroPrior_lantana_cutoff

end FiveSeedForest
end

section
-- lantana/LantanaPositive.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem uroPrior_lantana_positive (H : LantanaBand d j a D k q)
    (P : uroPrior_LantanaPower t m v b C) (shape : q=C+2^m*(2^v-1)^2)
    (phase : (k+v+2)%4=t%4) :
    (k+2=t ∧ v%4=0 ∧ 1≤v ∧ v<b) ∨
    (k=t ∧ v%4=2 ∧ b<v ∧ m=0) := by
  obtain ⟨lo,hi⟩ := lantana_bound H
  have vp : 1≤v := by
    by_contra! no
    have total := P.total
    have big := P.big
    have bt := P.bt
    have side := P.side
    rw [P.cc,show t-b=0 by omega,show v=0 by omega] at shape
    simp at shape
    have p : 0<2^k := by positivity
    omega
  obtain ⟨lb,ub,two,three,one⟩ := uroPrior_lantana_plus P shape vp
  obtain ⟨more,less⟩ := uroPrior_lantana_cutoff P shape vp
  have kt : k<t+1 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    rw [pow_succ'];omega
  have tk : t<k+4 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    rw [pow_add 2 k 4]
    rw [pow_add] at hi
    omega
  rcases (show k=t ∨ k+1=t ∨ k+2=t ∨ k+3=t by omega) with rfl|eq|eq|eq
  · exact Or.inr ⟨rfl,by omega,more lo⟩
  · have l := three (by omega)
    rw [←eq,pow_succ'] at l ub
    exact False.elim (hlsPrior_lantana_middle H (by omega) (by omega))
  · have comp := less (by rwa [←eq])
    have := P.odd
    exact Or.inl ⟨eq,by omega,by omega,by omega⟩
  have v1 : v=1 := by
    by_contra no
    have l := two (by omega)
    rw [←eq,pow_add] at l
    rw [pow_add] at hi
    omega
  have top := one v1
  rw [←eq,pow_add] at top lb
  exact False.elim (hlsPrior_lantana_middle H (by omega) (by omega))

#print axioms uroPrior_lantana_positive

end FiveSeedForest
end

section
-- lantana/LantanaMinus.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem uroPrior_lantana_minus (P : uroPrior_LantanaPower t m v b C) (shape : q=C+2^m*(2^v+1)^2) :
    2^t<q ∧ q<8*2^t ∧ (1≤v → q<4*2^t) ∧ (2≤v → q<2*2^t) ∧
    (v=0 → 4*2^t<q ∧ 2*q≤9*2^t) := by
  obtain ⟨cp,cl,pw⟩ := uroPrior_lantana_pow P
  have pos : 0<2^v := by positivity
  have top : 0<2^t := by positivity
  have h := Nat.pow_le_pow_left (show 2^v≤2^v+1 by omega) 2
  have i := Nat.pow_le_pow_left (show 2^v+1≤2*2^v by omega) 2
  refine ⟨?_,?_,?_,?_,?_⟩
  · nlinarith only [shape,pw,cp,Nat.mul_le_mul_left (2^m) h]
  · nlinarith only [shape,pw,cl,top,Nat.mul_le_mul_left (2^m) i]
  · intro le
    have k : 2≤2^v := Nat.pow_le_pow_right (by decide : 0<2) le
    have cmp := Nat.pow_le_pow_left (show 2*(2^v+1)≤3*2^v by omega) 2
    nlinarith only [shape,pw,cl,top,Nat.mul_le_mul_left (2^m) cmp]
  · intro le
    have k : 4≤2^v := Nat.pow_le_pow_right (by decide : 0<2) le
    have cmp := Nat.pow_le_pow_left (show 4*(2^v+1)≤5*2^v by omega) 2
    nlinarith only [shape,pw,cl,top,Nat.mul_le_mul_left (2^m) cmp]
  intro eq
  rw [eq] at pw shape
  omega

#print axioms uroPrior_lantana_minus

end FiveSeedForest
end

section
-- lantana/LantanaNegative.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def uroPrior_LantanaPhase (k t v C : ℕ) : Prop :=
  (v%4=3 ∧ C=1 ∧ k%4=t%4) ∨
  (v%4=1 ∧ k%4=(t+2)%4) ∨
  (v%4=0 ∧ k%4=(t+1)%4)

theorem uroPrior_lantana_negative (H : LantanaBand d j a D k q)
    (P : uroPrior_LantanaPower t m v b C) (shape : q=C+2^m*(2^v+1)^2)
    (va : v≤a) (phase : uroPrior_LantanaPhase k t v C) : False := by
  obtain ⟨lo,hi⟩ := lantana_bound H
  obtain ⟨lb,ub,one,two,zero⟩ := uroPrior_lantana_minus P shape
  have kt : k<t+3 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    rw [pow_add];omega
  have tk := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (lb.trans_le hi)
  rcases phase with ⟨mod,rfl,pr⟩|⟨mod,pr⟩|⟨mod,pr⟩
  · have := P.total
    have := uroPrior_lantana_shift H shape (by omega) (by omega) va
    omega
  · have h := one (by omega)
    rw [show k=t+2 by omega,pow_add] at lo
    omega
  have eq : k=t+1 := by omega
  have v0 : v=0 := by
    by_contra no
    have h := two (by omega)
    rw [eq,pow_succ'] at lo
    omega
  obtain ⟨left,right⟩ := zero v0
  exact hlsPrior_lantana_middle H (by rw [eq,pow_succ'];omega) (by rw [eq,pow_succ'];omega)

#print axioms uroPrior_lantana_negative

end FiveSeedForest
end

section
-- lantana/LantanaExclude.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem uroPrior_lantana_exclude (H : LantanaBand d j a D k q)
    (P : uroPrior_LantanaPower t m v b C) (shape : q=C+2^m*(2^v-1)^2)
    (phase : (k+v+2)%4=t%4)
    (ba : b≤a) (mp : 0<M) (scale : M*(2^a)^2=2^j*2^k)
    (eq : 2^j*q=M*D^2+(C+q*D))
    (cle : C≤2^a) (tiny : (2*q+1)*2^v<2^(a-b))
    (room : v+1+(v+1)≤j)
    (upper : m=0 → ∃ f x, C=2^(j-x) ∧ NettleUpper e d f x j h q) : False := by
  have bt := P.bt
  have total := P.total
  have cc := P.cc
  rcases uroPrior_lantana_positive H P shape phase with ⟨kt,mod,vp,vb⟩|⟨kt,mod,bv,mz⟩
  · have := uroPrior_lantana_high H.legal H.pos H.sum H.room vp vb ba (by omega : k+2=m+2*v)
      (by omega) (by rwa [kt]) shape mp scale eq H.high cle tiny
    have := P.odd
    omega
  obtain ⟨f,x,Cx,W⟩ := upper mz
  have dist := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (cc.symm.trans Cx).le
  rw [Cx,mz,pow_zero,one_mul] at shape
  have := hlsPrior_lantana_upper W H.legal shape (by omega) room (by omega)
  omega

#print axioms uroPrior_lantana_exclude

end FiveSeedForest
end

section
-- lantana/LantanaFive.lean
open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem uroPrior_lantana_mod (k : ℕ) : 2^k ≡ 2^(k%4) [MOD 5] := by
  have h := (show 2^4 ≡ 1 [MOD 5] by decide).pow (k/4)
  rw [←pow_mul,one_pow] at h
  have r := h.mul_right (2^(k%4))
  rwa [←pow_add,one_mul,Nat.div_add_mod] at r

theorem uroPrior_lantana_five (n L w : ℕ) (odd : n%2=1)
    (hit : 2^(n+L)+2^L+2^w ≡ 2^(2*n+w) [MOD 5]) :
    (n%4=1 ∧ L%4=w%4) ∨ (n%4=3 ∧ L%4=(w+1)%4) := by
  have h := ((((uroPrior_lantana_mod (n+L)).add (uroPrior_lantana_mod L)).add
    (uroPrior_lantana_mod w)).symm.trans hit).trans (uroPrior_lantana_mod (2*n+w))
  rw [Nat.add_mod n L,show (2*n+w)%4=(2*(n%4)+w%4)%4 by omega] at h
  have tab : ∀ a<4, ∀ b<4, ∀ c<4, a%2≠1 ∨
      (2^((a+b)%4)+2^b+2^c)%5 ≠ 2^((2*a+c)%4)%5 ∨
      (a=1 ∧ b=c) ∨ (a=3 ∧ b=(c+1)%4) := by
      intro a ha b hb c hc
      interval_cases a <;> interval_cases b <;> interval_cases c <;> decide
  have := tab (n%4) (by omega) (L%4) (by omega) (w%4) (by omega)
  unfold Nat.ModEq at h
  omega

theorem uroPrior_lantana_sign (H : KalmiaSide e d j h u q C) (odd : Odd e)
    (dm : d ≡ 1 [MOD 5]) (cc : C=2^w)
    (form : q=1+2^u+2^r*C+2^(r/2+(u+3)/2))
    (fac : e=p*r) (cl : p%8=3) (orr : Odd r) :
    (r%4=1 ∧ (r/2+(u+3)/2)%4=(r+w)%4) ∨
    (r%4=3 ∧ (r/2+(u+3)/2)%4=(r+w+1)%4) := by
  let n := p/2*r
  let L := r/2+(u+3)/2
  have op : Odd p := Nat.odd_iff.mpr (by omega)
  have rr := Nat.odd_iff.mp orr
  have nr : n%4=r%4 := by
    unfold n
    rw [Nat.mul_mod,show p/2%4=1 by omega,one_mul,Nat.mod_mod]
  have mid := hlsPrior_kalmia_half op orr fac
  have er : e=2*n+r := by
    have := Nat.odd_iff.mp odd
    unfold n;omega
  have hit := kalmia_partner H odd dm
  rw [form,cc,←pow_add,←pow_add,←pow_add] at hit
  have rel : 2^(n+L)+2^L+2^(r+w) ≡ 2^(2*n+(r+w)) [MOD 5] := by
    apply Nat.ModEq.add_left_cancel' (1+2^u)
    rw [show 2*n+(r+w)=e+w by omega,
      show n+L=e/2+(u+3)/2 by unfold n L;omega]
    unfold L
    convert hit using 1
    ring
  have := uroPrior_lantana_five n L (r+w) (by omega) rel
  rw [nr] at this
  exact this

#print axioms uroPrior_lantana_mod
#print axioms uroPrior_lantana_five
#print axioms uroPrior_lantana_sign

end FiveSeedForest
end

section
-- lantana/LantanaShape.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def uroPrior_LantanaSides (e d j h u q C r t m v b : ℕ) : Prop :=
  (C=1 ∧ PeonyLower e d j h u q ∧ b=t ∧
    ((t=u ∧ m=r ∧ u=r+2*v) ∨ (t=r ∧ m=u ∧ r=u+2*v))) ∨
  (C=2^u ∧ (∃ f x, u=j-x ∧ NettleUpper e d f x j h q) ∧
    b=r ∧ t=u+r ∧ m=0 ∧ u+r=2*v)

theorem uroPrior_lantana_sides (H : KalmiaSide e d j h u q C) (ou : u%2=1) (orr : r%2=1) :
    ∃ t m v b, uroPrior_LantanaSides e d j h u q C r t m v b := by
  rcases H with ⟨cc,W⟩|⟨cc,W⟩
  · rcases le_total r u with le|le
    · exact ⟨u,r,(u-r)/2,u,Or.inl ⟨cc,W,rfl,Or.inl ⟨rfl,rfl,by omega⟩⟩⟩
    exact ⟨r,u,(r-u)/2,r,Or.inl ⟨cc,W,rfl,Or.inr ⟨rfl,rfl,by omega⟩⟩⟩
  exact ⟨u+r,0,(u+r)/2,r,Or.inr ⟨cc,W,rfl,rfl,rfl,by omega⟩⟩

theorem uroPrior_lantana_shape (H : uroPrior_LantanaSides e d j h u q C r t m v b)
    (ou : u%2=1) (orr : r%2=1) (rr : 7≤r) :
    uroPrior_LantanaPower t m v b C ∧ t+m=u+r ∧ r/2+(u+3)/2=m+v+1 ∧
    1+2^u+2^r*C=C+2^t+2^m ∧
    (m=0 → ∃ f x,C=2^(j-x) ∧ NettleUpper e d f x j h q) := by
  rcases H with ⟨rfl,_,bt,L⟩|⟨rfl,⟨f,x,ux,W⟩,br,tm,mz,eq⟩
  · have top : t=m+2*v := by omega
    have odd : t%2=1 := by omega
    have bound : 7≤t := by omega
    refine ⟨⟨top,by omega,by omega,by omega,by rw [bt,Nat.sub_self,pow_zero],Or.inr bt⟩,
      by omega,by omega,?_,by intro;exfalso;omega⟩
    rw [mul_one]
    rcases L with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> omega
  refine ⟨⟨by omega,by omega,by omega,by omega,by rw [show t-b=u by omega],Or.inl mz⟩,
    by omega,by omega,?_,fun _ => ⟨f,x,by rw [ux],W⟩⟩
  rw [←pow_add,show r+u=t by omega,mz,pow_zero]
  omega

#print axioms uroPrior_lantana_sides
#print axioms uroPrior_lantana_shape

end FiveSeedForest
end

section
-- lantana/LantanaPhase.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 330000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem uroPrior_lantana_phase (H : uroPrior_LantanaSides e d j h u q C r t m v b)
    (ou : u%2=1) (orr : r%2=1) (oh : h%2=1)
    (scale : 2*k+4*h=e+u) (fac : e=p*r) (cl : p%8=3)
    (test : (r%4=1 ∧ (r/2+(u+3)/2)%4=(r+(t-b))%4) ∨
      (r%4=3 ∧ (r/2+(u+3)/2)%4=(r+(t-b)+1)%4)) :
    uroPrior_LantanaPhase k t v C := by
  have er : e%8=(3*r)%8 := by
    rw [fac,Nat.mul_mod p r,cl,Nat.mul_mod 3 r]
  have key : (k+v+2)%4=(t+r)%4 := by
    have sum : 2*t=u+r+2*v := by
      rcases H with ⟨_,_,_,L⟩|⟨_,_,_,tm,_,eq⟩ <;> omega
    clear H fac cl test
    omega
  have shape : ((r/2+(u+3)/2)+(v))=r+(t-b)+1 ∨
      ((r/2+(u+3)/2)=r+(t-b)+1+v ∧ C=1) := by
    rcases H with ⟨cc,_,bt,L⟩|⟨_,_,br,tm,mz,eq⟩
    · rcases L with ⟨tu,mr,ur⟩|⟨tr,mu,ru⟩
      · right;exact ⟨by omega,cc⟩
      left;omega
    left;omega
  clear H er fac cl scale oh ou orr
  have pieces : (v%4=3 ∧ C=1 ∧ r%4=1) ∨ (v%4=1 ∧ r%4=1) ∨ (v%4=0 ∧ r%4=3) := by
    generalize r/2+(u+3)/2=L at test shape
    generalize r+(t-b)=B at test shape
    clear key
    rcases test with ⟨hr,h⟩|⟨hr,h⟩ <;> rcases shape with h'|⟨h',hc⟩ <;> omega
  clear test shape
  unfold uroPrior_LantanaPhase
  rcases pieces with ⟨a,c,b'⟩|⟨a,b'⟩|⟨a,b'⟩
  · exact Or.inl ⟨a,c,by omega⟩
  · exact Or.inr (Or.inl ⟨a,by omega⟩)
  exact Or.inr (Or.inr ⟨a,by omega⟩)

theorem uroPrior_lantana_equations (P : uroPrior_LantanaPower t m v b C)
    (mid : r/2+(u+3)/2=m+v+1) (top : 1+2^u+2^r*C=C+2^t+2^m) :
    (2^(r/2+(u+3)/2)+q=1+2^u+2^r*C → q=C+2^m*(2^v-1)^2) ∧
    (q=1+2^u+2^r*C+2^(r/2+(u+3)/2) → q=C+2^m*(2^v+1)^2) := by
  have pow := (uroPrior_lantana_pow P).2.2
  rw [mid,pow_succ',pow_add,top,pow]
  constructor
  · intro eq
    have add : 2^v-1+1=2^v :=
      Nat.sub_add_cancel (show 1≤2^v from (show 0<2^v by positivity))
    have sq : (2^v-1)^2+2*2^v=(2^v)^2+1 := by nlinarith only [congrArg (· ^ 2) add,add]
    nlinarith only [eq,congrArg (2^m*·) sq]
  intro eq
  rw [eq]
  ring

#print axioms uroPrior_lantana_phase
#print axioms uroPrior_lantana_equations

end FiveSeedForest
end

section
-- lantana/LantanaFrame.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem uroPrior_lantana_tiny (lim : 2*q+1<2^s) (room : 3*s<a) (le : v≤s) (le' : b≤s) :
    (2*q+1)*2^v<2^(a-b) := by
  apply (Nat.mul_lt_mul_of_pos_right lim (by positivity : 0<2^v)).trans_le
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms uroPrior_lantana_tiny

end FiveSeedForest
end

section
-- lantana/LantanaBoth.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem uroPrior_lantana_both (H : KalmiaSide e d j h u q C)
    (exactq : uroPrior_KalmiaExact p r u q C) (fac : e=p*r)
    (odd : Odd e) (ou : u%2=1) (oh : h%2=1)
    (legal : Ivy (d-1)) (res : d%8=1) (dm : d ≡ 1 [MOD 5])
    (near : (2^j-d)*2^h≤2*2^j)
    (span : u+r≤s) (room : 3*s<j-h) (deep : s<h)
    (lim : 2*q+1<2^s) (rr : 7≤r) (ht : 4*h≤e+1) : False := by
  have ord := (Nat.odd_mul.mp (show Odd (p*r) from fac ▸ odd)).2
  have orr := Nat.odd_iff.mp ord
  have oe := Nat.odd_iff.mp odd
  let k := (e+u)/2-2*h
  have scale : 2*k+4*h=e+u := by unfold k;omega
  obtain ⟨band,cle,M,mp,ax,eq⟩ := lantana_frame H scale legal res near span room deep lim rr
  obtain ⟨t,m,v,b,W⟩ := uroPrior_lantana_sides H ou orr
  obtain ⟨P,total,mid,top,upper⟩ := uroPrior_lantana_shape W ou orr rr
  have tv := P.total
  have bt := P.bt
  have va : v≤j-h := by omega
  have guard : b≤j-h := by omega
  have width : v+1+(v+1)≤j := by omega
  have tiny := uroPrior_lantana_tiny (v:=v) (b:=b) lim room (by omega) (by omega)
  obtain ⟨plus,minus⟩ := uroPrior_lantana_equations (q:=q) P mid top
  rcases exactq with ⟨cl,qf⟩|⟨cl,qf⟩
  · have er : e%8=r%8 := by rw [fac,Nat.mul_mod p r,cl,one_mul,Nat.mod_mod]
    have phase : (k+v+2)%4=t%4 := by
      clear H band W ax eq top qf tiny
      omega
    exact uroPrior_lantana_exclude (e:=e) (h:=h) band P (plus qf) phase guard mp ax eq cle tiny width upper
  have test := uroPrior_lantana_sign H odd dm P.cc qf fac cl ord
  exact uroPrior_lantana_negative band P (minus qf) va (uroPrior_lantana_phase W ou orr oh scale fac cl test)

#print axioms uroPrior_lantana_both

end FiveSeedForest
end
