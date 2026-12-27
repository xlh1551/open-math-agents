import NandinaDensity

-- Earlier proofs that are absent from the selected imports.
-- Each name in this selection has the oncPrior_ prefix to allow full imports.

section
-- kalmia/KalmiaLimit.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem oncPrior_kalmia_small (H : KalmiaSide e d j h u q C)
    (bad : e+15<4*h+Nat.log 2 e) (pos : 0<e) :
    16*q^2<2^u*e := by
  have lim := (kalmia_limit H).2.2
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2^(4*h)))
  calc
    16*q^2*2^(4*h) < 16*2^(e+u+12) := by
      rw [mul_assoc];exact Nat.mul_lt_mul_of_pos_left lim (by decide)
    _ ≤ 2^u*2^(Nat.log 2 e)*2^(4*h) := by
      rw [show (16:ℕ)=2^4 by decide,←pow_add,←pow_add,←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 2^u*e*2^(4*h) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 pos.ne'))

#print axioms oncPrior_kalmia_small

end FiveSeedForest
end

section
-- myrtle/MyrtlePeriod.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem oncPrior_myrtle_period (op : Odd p) (oq : Odd r)
    (fac : e=p*r) (gap : r=p+g) :
    2^(e/2) ≡ 2^(g/2) [MOD p] ∧ 2^(e/2+g/2) ≡ 1 [MOD r] →
    2^e ≡ 2*2^g [MOD p] ∧ 2^(e+g) ≡ 2 [MOD r] := by
  have po := Nat.odd_iff.mp op
  have ro := Nat.odd_iff.mp oq
  have eo := Nat.odd_iff.mp (show Odd e by rw [fac];exact op.mul oq)
  intro h
  have a := (h.1.pow 2).mul_left 2
  have b := (h.2.pow 2).mul_left 2
  rw [←pow_mul,←pow_mul,←pow_succ',show e/2*2+1=e by omega,show g/2*2=g by omega] at a
  rw [←pow_mul,one_pow,mul_one,←pow_succ',show (e/2+g/2)*2+1=e+g by omega] at b
  exact ⟨a,b⟩

#print axioms oncPrior_myrtle_period

end FiveSeedForest
end

section
-- myrtle/MyrtlePair.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem oncPrior_myrtle_pair (H : KalmiaSide e d j h u q C)
    (pp : p.Prime) (rp : r.Prime) (op : Odd p) (oq : Odd r)
    (fac : e=p*r) (gap : r=p+g) (dv : d ≡ 1 [MOD e]) :
    q+2^(g/2+(u+3)/2) ≡ 1+2^u+2*C*2^g [MOD p] ∧
    2^g*q+2^(g/2+(u+3)/2) ≡ 2^g*(1+2^u)+2*C [MOD r] := by
  have odd : Odd e := by rw [fac];exact op.mul oq
  have po := Nat.odd_iff.mp op
  have ro := Nat.odd_iff.mp oq
  have half := hlsPrior_myrtle_half pp rp op oq fac gap
  obtain ⟨first,second⟩ := oncPrior_myrtle_period op oq fac gap half
  have rel := kalmia_partner H odd dv
  have a := rel.of_dvd (show p∣e by rw [fac];exact dvd_mul_right _ _)
  have b := (rel.of_dvd (show r∣e by rw [fac];exact dvd_mul_left _ _)).mul_left (2^g)
  constructor
  · have aux := (((half.1.symm.mul_right (2^((u+3)/2))).add_right q).trans a).trans
      ((first.mul_right C).add_left (1+2^u))
    rwa [←pow_add,add_comm _ q,mul_right_comm 2 (2^g) C] at aux
  have l : 2^g*(2^(e/2)*2^((u+3)/2)+q)=
      2^g*q+2^(e/2+g/2)*2^(g/2+(u+3)/2) := by
    rw [mul_add,←pow_add 2 (e/2+g/2),show e/2+g/2+(g/2+(u+3)/2)=g+(e/2+(u+3)/2) by omega,
      pow_add 2 g,pow_add 2 (e/2)]
    ring
  have rt : 2^g*(1+2^u+2^e*C)=2^g*(1+2^u)+2^(e+g)*C := by rw [pow_add];ring
  rw [l,rt] at b
  have aux := (((half.2.symm.mul_right (2^(g/2+(u+3)/2))).add_left (2^g*q)).trans b).trans
    ((second.mul_right C).add_left _)
  rwa [one_mul] at aux

#print axioms oncPrior_myrtle_pair

end FiveSeedForest
end

section
-- myrtle/MyrtleCombine.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem oncPrior_myrtle_combine (gap : r=p+g)
    (a : q+X ≡ 1+B+2*C*T [MOD p]) (b : T*q+X ≡ T*(1+B)+2*C [MOD r]) :
    g*T*q+X*r*T+2*C*p ≡ g*T*(1+B)+2*C*r*T^2+p*X [MOD p*r] := by
  have md := ((a.mul_right' r).mul_right T).add (b.symm.mul_left' p)
  apply Nat.ModEq.add_left_cancel' (p*T*(q+1+B))
  rw [gap] at md ⊢
  convert md using 1 <;> ring

#print axioms oncPrior_myrtle_combine

end FiveSeedForest
end

section
-- myrtle/MyrtleProduct.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem oncPrior_myrtle_distance (fac : e=p*r) (res : e%6=1) (gap : r=p+g) (sep : 0<g) :
    6∣g ∧ 6≤g := by
  have h : (p%6)*(r%6)%6=1 := by rwa [fac,Nat.mul_mod] at res
  have tab : ∀ a<6,∀ b<6,a*b%6=1 → a=b := by decide +kernel
  have := tab _ (Nat.mod_lt p (by decide : 0<6)) _ (Nat.mod_lt r (by decide : 0<6)) h
  omega

theorem oncPrior_myrtle_g (even : g%2=0) : g^2≤2^g := by
  have aux (k : ℕ) : 2*k≤2^k := by
    induction k with
    | zero => decide
    | succ k ih =>
      by_cases z : k=0
      · subst k;decide
      rw [pow_succ];omega
  have h := Nat.pow_le_pow_left (aux (g/2)) 2
  rwa [←pow_mul,show g/2*2=g by omega,show 2*(g/2)=g by omega] at h

theorem oncPrior_myrtle_product (near : p≤r)
    (sq : X^2=8*B*T) (gs : g^2≤T) (small : 16*q^2<B*(p*r))
    (window : B*T^3≤2*p^2) :
    4*g*q≤X*r ∧ X*T≤4*p := by
  have cap : p*r≤r^2 := by nlinarith only [Nat.mul_le_mul_right r near]
  constructor
  · have cmp := Nat.mul_le_mul gs small.le
    have second := Nat.mul_le_mul_left (T*B) cap
    have ref := congrArg (· * r^2) sq
    by_contra! no
    nlinarith only [cmp,second,ref,Nat.pow_lt_pow_left no (by decide : (2:ℕ)≠0),
      Nat.zero_le (T*B*r^2)]
  by_contra! no
  nlinarith only [window,congrArg (· * T^2) sq,
    Nat.pow_lt_pow_left no (by decide : (2:ℕ)≠0),Nat.zero_le (p^2)]

#print axioms oncPrior_myrtle_distance
#print axioms oncPrior_myrtle_g
#print axioms oncPrior_myrtle_product

end FiveSeedForest
end

section
-- myrtle/MyrtleBounds.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem oncPrior_myrtle_bounds (near : p<r) (pp : 0<p)
    (tp : 4≤T) (gt : g≤T) (br : 1≤B) (cr : 2*C≤p) (ap : 1≤A)
    (qt : 4*g*q≤X*r) (xt : X*T≤4*p) (sq : X^2=8*B*T)
    (lift : C*T^2≤2*A*p) :
    g*T*q+X*r*T+2*C*p<6*A*(p*r) ∧
    g*T*(1+B)+2*C*r*T^2+p*X<6*A*(p*r) := by
  have pw : p^2<p*r := by nlinarith only [Nat.mul_lt_mul_of_pos_left near pp]
  have big := Nat.mul_le_mul_right (p*r) ap
  have xr : X≤p := by
    have := Nat.mul_le_mul_left X tp
    omega
  constructor
  · nlinarith only [big,pw,Nat.mul_le_mul_right T qt,Nat.mul_le_mul_right r xt,
      Nat.mul_le_mul_right p cr]
  have m : g*T*(1+B)≤p^2 := by
    have a := Nat.mul_le_mul_left (g*T) br
    have b := Nat.mul_le_mul_right (B*T) gt
    have c := congrArg (· * T) sq
    have d := Nat.mul_le_mul_right X xt
    nlinarith only [a,b,c,d,Nat.mul_le_mul_left p xr]
  nlinarith only [big,pw,m,Nat.mul_le_mul_right r lift,Nat.mul_le_mul_left p xr]

theorem oncPrior_myrtle_upper (near : p≤r) (bp : 0<B) (rp : 0<r)
    (tp : 4≤T) (qt : 4*g*q≤X*r) (xt : X≤B*T) :
    g*T*q+X*r*T+2*B*p<g*T*(1+B)+2*B*r*T^2+p*X := by
  have bound := Nat.pow_le_pow_left tp 2
  nlinarith only [Nat.mul_le_mul_right T qt,Nat.mul_le_mul_right (r*T) xt,
    Nat.mul_le_mul_left B near,Nat.mul_le_mul_left (B*r) bound,
    show 0<B*r by positivity,Nat.zero_le (g*T*(1+B)),Nat.zero_le (p*X)]

#print axioms oncPrior_myrtle_bounds
#print axioms oncPrior_myrtle_upper

end FiveSeedForest
end

section
-- myrtle/MyrtleLift.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem oncPrior_myrtle_mod3 (gap : r=p+g) (dg : 6∣g) (tg : T=2^g) :
    g*T*q+X*r*T+2*C*p ≡ g*T*(1+B)+2*C*r*T^2+p*X [MOD 3] := by
  have tm : T ≡ 1 [MOD 3] := by
    obtain ⟨z,eq⟩ := dg
    rw [tg,eq,pow_mul]
    simpa only [one_pow] using (show 2^6 ≡ 1 [MOD 3] by decide).pow z
  have gm : g ≡ 0 [MOD 3] := Nat.modEq_zero_iff_dvd.mpr (by omega)
  have rm : r ≡ p [MOD 3] := by rw [gap];simpa using gm.add_left p
  have a := (((gm.mul tm).mul_right q).add ((rm.mul_left X).mul tm)).add_right (2*C*p)
  have b := (((gm.mul tm).mul_right (1+B)).add
    ((rm.mul_left (2*C)).mul (tm.pow 2))).add_right (p*X)
  apply a.trans
  apply Nat.ModEq.trans _ b.symm
  simp only [zero_mul,zero_add,mul_one,one_pow]
  rw [mul_comm X p,add_comm]

theorem oncPrior_myrtle_lift (res : (p*r)%6=1) (ap : A=2^a)
    (main : L ≡ R [MOD p*r]) (three : L ≡ R [MOD 3]) (even : L ≡ R [MOD 2*A])
    (lo : L<6*A*(p*r)) (hi : R<6*A*(p*r)) : L=R := by
  have ct : Nat.Coprime 3 (p*r) :=
    Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
  have co : Nat.Coprime (2*A) (3*(p*r)) := by
    rw [ap,←pow_succ']
    exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))).pow_left _
  have h := (Nat.modEq_and_modEq_iff_modEq_mul ct).mp ⟨three,main⟩
  have rel := (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨even,h⟩
  rw [show 2*A*(3*(p*r))=6*A*(p*r) by ring] at rel
  exact rel.eq_of_lt_of_lt lo hi

#print axioms oncPrior_myrtle_mod3
#print axioms oncPrior_myrtle_lift

end FiveSeedForest
end

section
-- myrtle/MyrtleEven.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem oncPrior_myrtle_even (eg : 2∣g) (at' : A∣T) (ac : A∣C) (ax : 2*A∣X) :
    g*T*q+X*r*T+2*C*p ≡ g*T*(1+B)+2*C*r*T^2+p*X [MOD 2*A] := by
  have d1 : 2*A∣g*T := mul_dvd_mul eg at'
  have d2 : 2*A∣2*C := Nat.mul_dvd_mul_left 2 ac
  have l : 2*A∣g*T*q+X*r*T+2*C*p :=
    dvd_add (dvd_add (dvd_mul_of_dvd_left d1 _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ax _) _)) (dvd_mul_of_dvd_left d2 _)
  have h : 2*A∣g*T*(1+B)+2*C*r*T^2+p*X :=
    dvd_add (dvd_add (dvd_mul_of_dvd_left d1 _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d2 _) _)) (dvd_mul_of_dvd_right ax _)
  exact (Nat.modEq_zero_iff_dvd.mpr l).trans (Nat.modEq_zero_iff_dvd.mpr h).symm

theorem oncPrior_myrtle_lower (ot : 4∣T) (ox : 4∣X) (op : Odd p) :
    g*T*q+X*r*T+2*1*p ≠ g*T*(1+B)+2*1*r*T^2+p*X := by
  have h := Nat.odd_iff.mp op
  have a : 4∣g*T*q := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ot _) _
  have b : 4∣X*r*T := dvd_mul_of_dvd_right ot _
  have c : 4∣g*T*(1+B) := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ot _) _
  have d : 4∣2*1*r*T^2 := dvd_mul_of_dvd_right (dvd_trans ot (dvd_pow_self T (by decide))) _
  have f : 4∣p*X := dvd_mul_of_dvd_right ox _
  omega

#print axioms oncPrior_myrtle_even
#print axioms oncPrior_myrtle_lower

end FiveSeedForest
end

section
-- myrtle/MyrtleSize.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem oncPrior_myrtle_size (ou : u%2=1) (gg : 6≤g) (eg : g%2=0)
    (ct : C=2^c) (cu : c≤u) (tt : (2^g)^2≤2*p) (cp : C*2^g≤2*p) :
    let T := 2^g
    let B := 2^u
    let X := 2^(g/2+(u+3)/2)
    let A := 2^(min c g)
    4≤T ∧ g≤T ∧ 4∣T ∧ 4∣X ∧ X≤B*T ∧ X^2=8*B*T ∧
    2*C≤p ∧ A∣T ∧ A∣C ∧ 2*A∣X ∧ C*T^2≤2*A*p := by
  intro T B X A
  have tp : 4≤T := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤g by omega)
  have lift : C*T^2≤2*A*p := by
    rcases le_total c g with lo|hi
    · have eq : A=C := by unfold A;rw [min_eq_left lo,ct]
      rw [eq]
      nlinarith only [Nat.mul_le_mul_left C (show T^2≤2*p from tt)]
    have eq : A=T := by unfold A;rw [min_eq_right hi]
    rw [eq]
    nlinarith only [Nat.mul_le_mul_right T (show C*T≤2*p from cp)]
  refine ⟨tp,(Nat.lt_two_pow_self (n:=g)).le,pow_dvd_pow 2 (show 2≤g by omega),
    pow_dvd_pow 2 (show 2≤g/2+(u+3)/2 by omega),?_,?_,?_,
    pow_dvd_pow 2 (min_le_right ..),?_,?_,lift⟩
  · unfold B T
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  · unfold X B T
    rw [←pow_mul,show (8:ℕ)=2^3 by decide,←pow_add,←pow_add]
    congr 1
    omega
  · have := Nat.mul_le_mul_left C tp
    change C*T≤2*p at cp
    omega
  · rw [ct];exact pow_dvd_pow 2 (min_le_left ..)
  · unfold A
    rw [←pow_succ']
    exact pow_dvd_pow 2 (by omega)

theorem oncPrior_myrtle_window (ou : u%2=1) (eg : g%2=0)
    (tt : 2^(2*g)≤2*p) (bt : 2^(u+g)≤2*p) :
    2^u*(2^g)^3≤2*p^2 := by
  have h : 2^(u+3*g+1)≤(2*p)*(2*p) := by
    rcases lt_or_ge u g with lo|hi
    · apply le_trans _ (Nat.mul_le_mul tt tt)
      rw [←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    apply le_trans _ (Nat.mul_le_mul bt bt)
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at h
  rw [←pow_mul,←pow_add,mul_comm g 3]
  nlinarith only [h]

#print axioms oncPrior_myrtle_size
#print axioms oncPrior_myrtle_window

end FiveSeedForest
end

section
-- myrtle/MyrtleExclude.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem oncPrior_myrtle_exclude (near : p<r) (pp : 0<p) (op : Odd p)
    (res : (p*r)%6=1) (gap : r=p+g) (dg : 6∣g)
    (ou : u%2=1) (ct : C=2^c) (cu : c≤u) (alt : C=1 ∨ C=2^u)
    (tt : (2^g)^2≤2*p) (cp : C*2^g≤2*p)
    (window : 2^u*(2^g)^3≤2*p^2) (small : 16*q^2<2^u*(p*r))
    (one : q+2^(g/2+(u+3)/2) ≡ 1+2^u+2*C*2^g [MOD p])
    (two : 2^g*q+2^(g/2+(u+3)/2) ≡ 2^g*(1+2^u)+2*C [MOD r]) : False := by
  let A := 2^(min c g)
  let T := 2^g
  let B := 2^u
  let X := 2^(g/2+(u+3)/2)
  have gg : 6≤g := by omega
  obtain ⟨tp,gt,ot,ox,xt,sq,cr,at',ac,ax,lift⟩ :=
    oncPrior_myrtle_size ou gg (by omega) ct cu tt cp
  obtain ⟨qt,prod⟩ := oncPrior_myrtle_product near.le sq (oncPrior_myrtle_g (by omega)) small window
  have br : 1≤B := show 0<2^u by positivity
  have ap : 1≤A := show 0<2^(min c g) by positivity
  obtain ⟨lo,hi⟩ := oncPrior_myrtle_bounds near pp tp gt br cr ap qt prod sq lift
  have main := oncPrior_myrtle_combine gap one two
  have three := oncPrior_myrtle_mod3 (q:=q) (C:=C) (X:=X) (B:=B) gap dg (rfl : T=2^g)
  have even := oncPrior_myrtle_even (q:=q) (r:=r) (p:=p) (B:=B) (show 2∣g by omega) at' ac ax
  have eq := oncPrior_myrtle_lift res (rfl : A=2^(min c g)) main three even lo hi
  rcases alt with low|high
  · rw [low] at eq
    exact oncPrior_myrtle_lower ot ox op eq
  rw [high] at eq
  exact (oncPrior_myrtle_upper near.le (by positivity) (pp.trans near) tp qt xt).ne eq

#print axioms oncPrior_myrtle_exclude

end FiveSeedForest
end

section
-- myrtle/MyrtleData.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem oncPrior_myrtle_data {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (rp : r.Prime) (fac : padicValNat 2 n=p*r)
    (near : p<r) (gap : r=p+g) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let u := elmDistance e (2*j)
    2^(2*g)≤2*p →
    (2^(u+g)≤2*p ∨ (2*j≤e ∧ 2^(u+3*g)≤2*p^2)) →
    4*h+Nat.log 2 e≤e+15 := by
  intro e j h u tt win
  by_contra no
  have bad : e+15<4*h+Nat.log 2 e := Nat.lt_of_not_ge no
  have res : e%6=1 := D.residue
  have odd : Odd e := Nat.odd_iff.mpr (by omega)
  have ou : u%2=1 := by unfold u elmDistance;omega
  have mr : (p*r)%6=1 := by rw [←fac];exact res
  obtain ⟨op,orr⟩ := Nat.odd_mul.mp (show Odd (p*r) from fac ▸ odd)
  obtain ⟨dg,gg⟩ := oncPrior_myrtle_distance fac res gap (by omega)
  obtain ⟨dp,_,dv⟩ := (camellia_residue D free).resolve_left no
  obtain ⟨F,m,_,val,_,mm,least,_,w,ht,_⟩ := camellia_decode D free
  have dvd : F.value∣2^e+1 := by rw [val];exact free.2.1
  obtain ⟨q,C,H⟩ := kalmia_index F mm least odd dvd
  rw [val,←w,←ht] at H
  change KalmiaSide e d j h u q C at H
  obtain ⟨one,two⟩ := oncPrior_myrtle_pair H pp rp op orr fac gap (jade_small_mod dv dp.pos).1
  have small : 16*q^2<2^u*(p*r) := by
    rw [←fac];exact oncPrior_kalmia_small H bad (by omega)
  have sqm : (2^g)^2≤2*p := by rw [←pow_mul,mul_comm g 2];exact tt
  have alt : C=1 ∨ C=2^u := H.imp And.left And.left
  obtain ⟨c,ct,cu⟩ : ∃ c, C=2^c ∧ c≤u := by
    rcases alt with l|r
    · exact ⟨0,l,by omega⟩
    exact ⟨u,r,le_rfl⟩
  refine oncPrior_myrtle_exclude near pp.pos op mr gap dg ou ct cu alt sqm ?_ ?_ small one two
  · rcases win with lo|⟨lo,_⟩
    · rw [pow_add] at lo
      exact (Nat.mul_le_mul_right _ (kalmia_limit H).2.1).trans lo
    have low : C=1 := by
      rcases H with ⟨cc,_⟩|⟨_,f,x,_,W⟩
      · exact cc
      have := W.split
      have := W.lt
      omega
    rw [low,one_mul]
    exact (Nat.pow_le_pow_right (by decide : 0<2) (show g≤2*g by omega)).trans tt
  rcases win with lo|⟨_,lo⟩
  · exact oncPrior_myrtle_window ou (by omega) tt lo
  rw [←pow_mul,←pow_add,mul_comm g 3]
  exact lo

#print axioms oncPrior_myrtle_data

end FiveSeedForest
end

section
-- myrtle/MyrtleRange.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem oncPrior_myrtle_log_bound (pos : 0<p) (le : a≤Nat.log 2 p+1) :
    2^a≤2*p := by
  apply (Nat.pow_le_pow_right (by decide : 0<2) le).trans
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 pos.ne')

theorem oncPrior_myrtle_log {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (rp : r.Prime) (fac : padicValNat 2 n=p*r) (near : p<r) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let u := elmDistance e (2*j)
    let g := r-p
    2*g≤Nat.log 2 p+1 →
    (u+g≤Nat.log 2 p+1 ∨ (2*j≤e ∧ u+3*g≤Nat.log 2 (p^2)+1)) →
    4*h+Nat.log 2 e≤e+15 := by
  intro e j h u g small win
  apply oncPrior_myrtle_data D free pp rp fac near (show r=p+g by unfold g;omega)
    (oncPrior_myrtle_log_bound pp.pos small)
  rcases win with lo|⟨left,lo⟩
  · exact Or.inl (oncPrior_myrtle_log_bound pp.pos lo)
  exact Or.inr ⟨left,oncPrior_myrtle_log_bound (pow_pos pp.pos 2) lo⟩

#print axioms oncPrior_myrtle_log_bound
#print axioms oncPrior_myrtle_log

end FiveSeedForest
end

section
-- orchid/OrchidCode.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem oncPrior_orchid_odd (a : w^2<4*Y*q) (b : 4*Y*q<w^2+8*Y)
    (c : w^2<4*Y*r) (d : 4*Y*r<w^2+8*Y) (oq : q%2=1) (orr : r%2=1) : q=r := by
  have qr : q<r+2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (4*Y))
    rw [mul_add];omega
  have rq : r<q+2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (4*Y))
    rw [mul_add];omega
  omega

#print axioms oncPrior_orchid_odd

end FiveSeedForest
end

section
-- poppy/PoppyBlocks.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def oncPrior_poppyBlocks {α : Type} [DecidableEq α] (S : ℕ → Finset α) : ℕ → Finset (ℕ × α)
  | 0 => (S 0).image (fun x => (0,x))
  | i+1 => oncPrior_poppyBlocks S i ∪ (S (i+1)).image (fun x => (i+1,x))

theorem oncPrior_poppy_member {α : Type} [DecidableEq α] (S : ℕ → Finset α) {x : α}
    (le : m ≤ i) (hx : x∈S m) : (m,x)∈oncPrior_poppyBlocks S i := by
  induction i,le using Nat.le_induction with
  | base =>
    cases m with
    | zero => exact mem_image.mpr ⟨_,hx,rfl⟩
    | succ m => rw [oncPrior_poppyBlocks];exact mem_union_right _ (mem_image.mpr ⟨_,hx,rfl⟩)
  | succ i _ ih =>
    rw [oncPrior_poppyBlocks]
    exact mem_union_left _ ih

#print axioms oncPrior_poppy_member

end FiveSeedForest
end

section
-- poppy/PoppyGap.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem oncPrior_poppy_distinct (lt : x<y) : x^2+y≤y^2 := by
  have a := Nat.mul_le_mul_left y (show x+1≤y from lt)
  have b := Nat.mul_le_mul_left x lt.le
  nlinarith only [a,b]

theorem oncPrior_poppy_gap (eq : x^2+B=y^2+C) (small : B<x) (other : C<x) : x=y := by
  rcases lt_trichotomy x y with lt|same|gt
  · have := oncPrior_poppy_distinct lt;omega
  · exact same
  have := oncPrior_poppy_distinct gt;omega

theorem oncPrior_poppy_shift (first : x^2+B=V+q^2)
    (second : y^2+C=K^2*V+q^2) (kp : 1≤K) (oy : y%2=1)
    (low : B<H) (high : C<H) (cap : q^2≤H) (big : K*(2*H)≤x) :
    K*x=y ∧ K%2=1 := by
  have k2 : 1≤K^2 := Nat.one_le_pow _ _ kp
  have bh := Nat.mul_lt_mul_of_pos_left low (show 0<K^2 by omega)
  have qh := Nat.mul_le_mul_left (K^2) cap
  have h := Nat.mul_le_mul_right H k2
  rw [one_mul] at h
  have up : 2*(K^2*H)≤K*x := by
    apply le_trans _ (Nat.mul_le_mul_left _ big)
    exact le_of_eq (by ring)
  have link : (K*x)^2+(K^2*B+q^2)=y^2+(K^2*q^2+C) := by
    nlinarith only [second,congrArg (K^2*·) first]
  have eq := oncPrior_poppy_gap link (by omega) (by omega)
  refine ⟨eq,?_⟩
  rw [←eq,Nat.mul_mod] at oy
  by_contra no
  rw [show K%2=0 by omega] at oy
  omega

#print axioms oncPrior_poppy_distinct
#print axioms oncPrior_poppy_gap
#print axioms oncPrior_poppy_shift

end FiveSeedForest
end

section
-- poppy/PoppyRecord.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem oncPrior_poppy_small (H : PoppyRecord e d b s m z h u q x) :
    4*2^u<(2^m)^2 := by
  have := H.scale
  have := H.ht
  rw [show (4:ℕ)=2^2 by decide,←pow_add,←pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem oncPrior_poppy_close (H : PoppyRecord e d b s m z h u q x)
    (J : PoppyRecord f g b s m z l v p y) : 2*f<3*e := by
  have := H.low
  have hi := J.high
  rw [pow_succ] at hi
  have a := H.split
  have c := J.split
  split at a <;> split at c <;> omega

theorem oncPrior_poppy_quotient (H : PoppyRecord e d b s m z h u q x)
    (J : PoppyRecord f g b s m z l v p y) : q=p := by
  obtain ⟨w,a,c,k⟩ := H.word
  obtain ⟨w',a',c',k'⟩ := J.word
  rw [show w'=w by omega] at c' k'
  exact oncPrior_orchid_odd c k c' k' H.oq J.oq

#print axioms oncPrior_poppy_small
#print axioms oncPrior_poppy_close
#print axioms oncPrior_poppy_quotient

end FiveSeedForest
end

section
-- poppy/PoppyCompare.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem oncPrior_poppy_compare (H : PoppyRecord e d b s m z h u q x)
    (J : PoppyRecord f g b s m z l v q y) (le : h≤l) : h=l ∧ x=y ∧ u=v ∧ e=f := by
  let r := l-h
  have := H.scale
  have := J.scale
  have := H.gap
  have := J.ht
  have := oncPrior_poppy_close H J
  have bound : 8*r≤e+2*s := by unfold r;omega
  have shift : (f+v)/2=r*2+(e+u)/2 := by unfold r;omega
  have next : y^2+4*2^v=(2^r)^2*(4*q*2^((e+u)/2))+q^2 := by
    rw [J.eq,shift,pow_add,←pow_mul]
    ring
  have kp : 1≤2^r := by exact (by positivity : 0<2^r)
  obtain ⟨same,odd⟩ := oncPrior_poppy_shift H.eq next kp J.ox (oncPrior_poppy_small H) (oncPrior_poppy_small J)
    (Nat.pow_le_pow_left H.cap 2) (H.big r bound)
  have rz : r=0 := by
    by_contra! n
    have dv : 2∣2^r := pow_dvd_pow 2 (show 1≤r by omega)
    omega
  rw [rz,pow_zero,one_mul] at same
  rw [rz,pow_zero,one_pow,one_mul,←same] at next
  have := H.eq
  have eq : u=v := Nat.pow_right_injective (by decide : 1<(2:ℕ)) (show 2^u=2^v by omega)
  unfold r at rz
  omega

#print axioms oncPrior_poppy_compare

end FiveSeedForest
end

section
-- poppy/PoppyUnique.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem oncPrior_poppy_cancel {P : ℕ} (od : d%2=1) (og : g%2=1) (ou : u%2=1)
    (a : P=1 ∨ P=2^u) (c : R=1 ∨ R=2^u) (eq : P*d=R*g) : d=g := by
  have dv : 2∣2^u := pow_dvd_pow 2 (show 1≤u by omega)
  have even (m : ℕ) : 2∣2^u*m := dvd_mul_of_dvd_left dv _
  rcases a with rfl|rfl <;> rcases c with rfl|rfl
  · simpa using eq
  · rw [one_mul] at eq
    have := even g
    omega
  · rw [one_mul] at eq
    have := even d
    omega
  exact Nat.eq_of_mul_eq_mul_left (by positivity) eq

theorem oncPrior_poppy_ordered (H : PoppyRecord e d b s m z h u q x)
    (J : PoppyRecord f g b s m z l v p y) (le : h≤l) : e=f ∧ d=g := by
  have eq := oncPrior_poppy_quotient H J
  subst p
  obtain ⟨rfl,rfl,rfl,rfl⟩ := oncPrior_poppy_compare H J le
  obtain ⟨M,a,L⟩ := H.link
  obtain ⟨N,c,R⟩ := J.link
  rw [mul_assoc] at L R
  exact ⟨rfl,oncPrior_poppy_cancel H.odd J.odd H.ou a c (by omega)⟩

theorem oncPrior_poppy_unique (H : PoppyRecord e d b s m z h u q x)
    (J : PoppyRecord f g b s m z l v p y) : e=f ∧ d=g := by
  rcases le_total h l with le|ge
  · exact oncPrior_poppy_ordered H J le
  obtain ⟨a,c⟩ := oncPrior_poppy_ordered J H ge
  exact ⟨a.symm,c.symm⟩

#print axioms oncPrior_poppy_cancel
#print axioms oncPrior_poppy_ordered
#print axioms oncPrior_poppy_unique

end FiveSeedForest
end

section
-- quill/QuillStrip.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem oncPrior_quill_shift (H : mhnPrior_QuillPath p) (i : ℕ) :
    ∃ y l : ℕ, mhnPrior_QuillPath y ∧ l≤4 ∧ (p-1)/2^i=(y-1)/2^l := by
  induction i using Nat.strong_induction_on generalizing p with
  | h i ih =>
    by_cases small : i≤4
    · exact ⟨p,i,H,small,rfl⟩
    obtain ⟨v,x,link,phase,unit,child⟩ := mhnPrior_quill_unfold H
    have xp := unit.1
    by_cases high : 5≤v
    · obtain ⟨y,path,_,eq⟩ := mhnPrior_quill_strip link phase unit child high
      obtain ⟨b,m,ln,ph,_,_⟩ := mhnPrior_quill_unfold path
      have even : 2∣y+1 := by
        rw [ln]
        exact dvd_trans (pow_dvd_pow 2 (show 1≤b by omega)) (dvd_mul_right _ _)
      rw [show i=4+(1+(i-5)) by omega,pow_add,←Nat.div_div_eq_div_mul,
        pow_add,←Nat.div_div_eq_div_mul,show (p-1)/2^4/2^1=(y-1)/2^1 by omega,
        Nat.div_div_eq_div_mul,←pow_add]
      exact ih _ (by omega) path
    have drop : (p-1)/2^v=x-1 := by
      rw [show v=1 by omega] at link ⊢
      omega
    rw [show i=v+(i-v) by omega,pow_add,←Nat.div_div_eq_div_mul,drop]
    exact ih _ (by omega) child

#print axioms oncPrior_quill_shift

end FiveSeedForest
end

section
-- quill/QuillBlocks.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem oncPrior_quill_total {α : Type} [DecidableEq α] (S : ℕ → Finset α) (A : ℕ)
    (bound : ∀i,33^i*(S i).card≤A*40^i) (t : ℕ) :
    33^t*(oncPrior_poppyBlocks S t).card≤8*A*40^t := by
  induction t with
  | zero =>
    rw [oncPrior_poppyBlocks]
    apply (Nat.mul_le_mul_left _ card_image_le).trans
    exact (bound 0).trans (by omega)
  | succ t ih =>
    have le : (oncPrior_poppyBlocks S (t+1)).card≤(oncPrior_poppyBlocks S t).card+(S (t+1)).card := by
      rw [oncPrior_poppyBlocks]
      exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    apply (Nat.mul_le_mul_left _ le).trans
    rw [mul_add]
    apply (Nat.add_le_add_left (bound (t+1)) _).trans
    rw [pow_succ,pow_succ,mul_right_comm]
    rw [←mul_assoc A,←mul_assoc (8*A),mul_assoc 8 A]
    rw [mul_assoc 8 A] at ih
    omega

#print axioms oncPrior_quill_total

end FiveSeedForest
end

section
-- quill/QuillSamples.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def oncPrior_quillSamples (n : ℕ) :=
  ((range 5) ×ˢ mhnPrior_quillAll (n+4)).image fun c => (c.2/2^c.1)%2^n

attribute [local irreducible] mhnPrior_quillAll in
theorem oncPrior_quill_sample (H : mhnPrior_QuillPath p) (n i : ℕ) : (p-1)/2^i%2^n∈oncPrior_quillSamples n := by
  obtain ⟨y,l,path,le,eq⟩ := oncPrior_quill_shift H i
  refine mem_image.mpr ⟨(l,(y-1)%2^(n+4)),
    mem_product.mpr ⟨mem_range.mpr (by omega),mhnPrior_quill_all_mem path _⟩,?_⟩
  dsimp only
  rw [eq]
  have cut (t : ℕ) : (t%2^(l+n))/2^l=t/2^l%2^n := by
    have pos : 0<2^l := by positivity
    rw [pow_add,Nat.mod_mul,Nat.add_mul_div_left _ _ pos,
      Nat.div_eq_of_lt (Nat.mod_lt _ pos),zero_add]
  rw [←cut,←cut (y-1),Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (show l+n≤n+4 by omega))]

noncomputable def oncPrior_quillBuckets := oncPrior_poppyBlocks (oncPrior_poppyBlocks oncPrior_quillSamples)

theorem oncPrior_quill_samples (m : ℕ) : 33^m*(oncPrior_quillSamples m).card≤2^23*40^m := by
  have bd : (oncPrior_quillSamples m).card≤5*(mhnPrior_quillAll (m+4)).card := by
    unfold oncPrior_quillSamples
    apply card_image_le.trans
    rw [card_product,card_range]
  have cap := Nat.mul_le_mul_left 5 (mhnPrior_quill_all_count (m+4))
  rw [mul_left_comm 5,pow_add,pow_add] at cap
  have step : 5*776057*40^4≤2^23*(33:ℕ)^4 := by decide
  apply (Nat.mul_le_mul_left _ bd).trans
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(33:ℕ)^4)
  calc
    _ = 33^m*33^4*(5*(mhnPrior_quillAll (m+4)).card) := by ring
    _ ≤ _ := cap
    _ = (5*776057*40^4)*40^m := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ step
    _ = _ := by ring

theorem oncPrior_quill_words (t : ℕ) : 33^t*(oncPrior_quillBuckets t).card≤2^29*40^t :=
  oncPrior_quill_total _ (8*2^23) (oncPrior_quill_total _ (2^23) oncPrior_quill_samples) t

#print axioms oncPrior_quill_sample
#print axioms oncPrior_quill_samples
#print axioms oncPrior_quill_words

end FiveSeedForest
end

section
-- quill/QuillWord.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

attribute [local irreducible] mhnPrior_quillAll

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem oncPrior_quill_word (band : LantanaBand d j a D k q) (path : mhnPrior_QuillPath d) (ma : m≤a) (mn : m≤n) :
    ∃ z∈oncPrior_quillSamples n, z%2^m+D/2^(a-m)+1=2*2^m := by
  let Z := 2^(a-m)
  have zp : 0<Z := by unfold Z;positivity
  refine ⟨(d-1)/Z%2^n,oncPrior_quill_sample path _ _,?_⟩
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 mn)]
  have eq : 2^a=2^m*Z := by unfold Z;rw [←pow_add,Nat.add_sub_of_le ma]
  have low := band.low
  have high := band.high
  rw [eq] at low high
  apply orchid_digits ((Nat.le_div_iff_mul_le zp).mpr low)
    ((Nat.div_lt_iff_lt_mul zp).mpr (by rwa [mul_assoc]))
  have sum := band.sum
  obtain ⟨l,r⟩ := nerine_floor (d-1) zp
  obtain ⟨v,w⟩ := nerine_floor D zp
  rw [show j=(j-a)+a by have := band.room;omega,pow_add,eq,←mul_assoc] at sum
  rw [add_mul,one_mul] at r w
  have pos := band.pos
  have below : (d-1)/Z+D/Z<2^(j-a)*2^m := by
    apply lt_of_mul_lt_mul_right _ zp.le
    rw [add_mul];omega
  have above : 2^(j-a)*2^m<(d-1)/Z+D/Z+2 := by
    apply lt_of_mul_lt_mul_right _ zp.le
    rw [add_mul,add_mul];omega
  change 2^m∣(d-1)/Z+D/Z+1
  rw [show (d-1)/Z+D/Z+1=2^(j-a)*2^m by omega]
  exact dvd_mul_left _ _

#print axioms oncPrior_quill_word

end FiveSeedForest
end

section
-- quill/QuillBuild.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

attribute [local irreducible] mhnPrior_quillAll

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem oncPrior_quill_build (H : KalmiaSide e d j h u q C) (large : 65536≤e)
    (odd : Odd e) (path : WattlePath d) (edt : mhnPrior_QuillPath d) (eight : d%8=1)
    (near : (2^j-d)*2^h≤2*2^j) (ht : 4*h≤e+1)
    (gap : e+4-4*h+12≤Nat.log 2 e)
    (width : 104*u<e) (distance : u=elmDistance e (2*j)) :
    ∃ b m z x : ℕ, b<2 ∧ z∈oncPrior_quillSamples m ∧ 2*m=u+(e+4-4*h) ∧
      PoppyRecord e d b (Nat.log 2 e) m z h u q x := by
  have grow := (nerine_growth (show 361≤e by omega)).2
  have oe := Nat.odd_iff.mp odd
  unfold elmDistance at distance
  have ou : u%2=1 := by omega
  let k := (e+u)/2-2*h
  have sc : 2*k+4*h=e+u := by unfold k;omega
  have lim := nerine_limit H sc (show k≤u+Nat.log 2 e+4 by omega)
  have band := (lantana_frame (r:=7) (s:=u+Nat.log 2 e+11) H sc (wattle_ivy path) eight near
    (by omega) (by omega) (by omega) lim le_rfl).1
  have oq : q%2=1 := by
    have h8 := kalmia_eight H odd (by omega) eight
    have dv : 2∣2^u := pow_dvd_pow 2 (show 1≤u by omega)
    unfold Nat.ModEq at h8
    omega
  obtain ⟨x,low,eq,ox,link⟩ := poppy_root H (show 2*((e+u)/2)=e+u by omega)
  have ma : k+2≤j-h := by omega
  obtain ⟨z,hz,word⟩ := oncPrior_quill_word band edt ma le_rfl
  obtain ⟨l,r⟩ := orchid_scale band ma
  let s := Nat.log 2 e
  refine ⟨if 2*e<3*2^s then 0 else 1,k+2,z,x,by split <;> decide,hz,by omega,?_⟩
  refine ⟨Nat.pow_log_le_self 2 (by omega),Nat.lt_pow_succ_log_self (by decide) _,rfl,
    ht,by omega,by omega,ou,by omega,oq,(lantana_bound band).2,by omega,
    ⟨_,word,l,r⟩,?_,eq,link⟩
  intro v small
  apply le_trans _ low
  rw [←pow_mul,←pow_succ',←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms oncPrior_quill_build

end FiveSeedForest
end

section
-- quill/QuillData.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

attribute [local irreducible] mhnPrior_quillAll

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem oncPrior_quill_data (bad : PoppyBad e d) :
    ∃ b m z u q x : ℕ, b<2 ∧ z∈oncPrior_quillSamples m ∧ 2*m=poppyWidth e d ∧
      PoppyRecord e d b (Nat.log 2 e) m z (bayHeight d) u q x := by
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  let E := padicValNat 2 n
  have no : ¬4*bayHeight d+Nat.log 2 E≤E+15 := Nat.not_le_of_gt fail
  have odd : Odd E := Nat.odd_iff.mpr (by have : E%6=1 := D.residue;omega)
  obtain ⟨large,width,_,_,low,cap,_⟩ := (gardenia_data D free).resolve_left no
  obtain ⟨dp,path,dv⟩ := (camellia_residue D free).resolve_left no
  obtain ⟨F,m,_,val,_,mm,least,prime,w,cost,_⟩ := camellia_decode D free
  have dvd : F.value∣2^E+1 := by rw [val];exact free.2.1
  rw [cost] at fail
  have single := nerine_single F mm least odd dvd (by omega) (by omega)
  have edt := mhnPrior_quill_path F prime mm single (nettle_value_large F mm least) odd dvd
  rw [val] at edt
  rw [←cost] at fail
  obtain ⟨q,C,H⟩ := kalmia_index F mm least odd dvd
  rw [val,←w,←cost] at H
  obtain ⟨b,k,z,x,hb,hz,scale,record⟩ := oncPrior_quill_build H large odd path edt
    (jade_small_mod dv dp.pos).2.2 (lantana_near D free fail)
    (fern_candidate D free) (by omega) width rfl
  exact ⟨b,k,z,_,q,x,hb,hz,scale,record⟩

#print axioms oncPrior_quill_data

end FiveSeedForest
end
