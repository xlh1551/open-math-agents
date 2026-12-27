import HalesiaBound

-- Earlier proofs that are absent from the selected imports.
-- Each name in this selection has the hlsPrior_ prefix to allow full imports.

section
-- jade/JadeSmall.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hlsPrior_jade_one (res : e%8=1) : 2^(e/2) ≡ 1 [MOD 15] := by
  rw [show e/2=4*(e/8) by omega,pow_mul]
  simpa only [one_pow] using (show 2^4 ≡ 1 [MOD 15] by decide).pow (e/8)

theorem hlsPrior_jade_difference (le : x<y) (hit : x ≡ y [MOD e]) :
    ∃k,0<k ∧ x+e*k=y := by
  obtain ⟨k,eq⟩ := (Nat.modEq_iff_dvd' le.le).mp hit
  refine ⟨k,?_,by omega⟩
  by_contra! no
  rw [show k=0 by omega,mul_zero] at eq
  omega

#print axioms hlsPrior_jade_one
#print axioms hlsPrior_jade_difference

end FiveSeedForest
end

section
-- kalmia/KalmiaSigns.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hlsPrior_kalmia_half (op : Odd p) (orr : Odd r) (fac : e=p*r) :
    e/2=p/2*r+r/2 := by
  have hp : p=p/2*2+1 := by have := Nat.odd_iff.mp op;omega
  have hr : r=r/2*2+1 := by have := Nat.odd_iff.mp orr;omega
  have eq : e=(p/2*r+r/2)*2+1 := by
    rw [fac]
    nlinarith only [congrArg (· * r) hp,hr]
  omega

theorem hlsPrior_kalmia_plus (op : Odd p) (orr : Odd r) (fac : e=p*r)
    (sign : 2^(p/2) ≡ 1 [MOD L]) :
    2^(e/2) ≡ 2^(r/2) [MOD L] ∧ 2^e ≡ 2^r [MOD L] := by
  have hm : 2^(e/2) ≡ 2^(r/2) [MOD L] := by
    rw [hlsPrior_kalmia_half op orr fac,pow_add,pow_mul]
    simpa only [one_pow,one_mul] using (sign.pow r).mul_right (2^(r/2))
  have odd := Nat.odd_iff.mp (show Odd e by rw [fac];exact op.mul orr)
  have rr := Nat.odd_iff.mp orr
  refine ⟨hm,?_⟩
  have l := (hm.pow 2).mul_right 2
  rwa [←pow_mul,←pow_mul,←pow_succ,←pow_succ,show e/2*2+1=e by omega,
    show r/2*2+1=r by omega] at l

#print axioms hlsPrior_kalmia_half
#print axioms hlsPrior_kalmia_plus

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

theorem hlsPrior_kalmia_pos (H : KalmiaSide e d j h u q C)
    (op : Odd p) (orr : Odd r) (fac : e=p*r)
    (dm : d ≡ 1 [MOD L]) (sign : 2^(p/2) ≡ 1 [MOD L]) :
    2^(r/2+(u+3)/2)+q ≡ 1+2^u+2^r*C [MOD L] := by
  have odd : Odd e := by rw [fac];exact op.mul orr
  obtain ⟨half,pow⟩ := hlsPrior_kalmia_plus op orr fac sign
  have mid := (kalmia_partner H odd dm).trans ((pow.mul_right C).add_left _)
  rw [pow_add]
  exact ((half.symm.mul_right _).add_right q).trans mid

#print axioms hlsPrior_kalmia_pos

end FiveSeedForest
end

section
-- lantana/LantanaGap.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hlsPrior_lantana_div (zp : 0<Z) (lo : z+Z<W*Z) (hi : W*Z≤z+2*Z) :
    z/Z+2=W := by
  have h₁ := Nat.div_mul_le_self z Z
  have h₂ : z<(z/Z+1)*Z := by
    exact (Nat.div_lt_iff_lt_mul zp).mp (by omega)
  rw [add_mul,one_mul] at h₂
  have left : z/Z+1<W := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le Z)
    rw [add_mul,one_mul]
    omega
  have right : W<z/Z+3 := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le Z)
    rw [add_mul]
    omega
  omega

theorem hlsPrior_lantana_gap (legal : Ivy (d-1)) (dp : 0<d) (sum : d+D=2^j)
    (room : a<j) (start : 1≤v) (stop : v≤b) (endbit : b≤a)
    (lo : 2*2^a+2^(a-b)≤D+2^(a+1-v))
    (hi : D+2^(a+1-v)<2*2^a+2*2^(a-b)) : (b-v)%4=0 := by
  let Y := 2^(a+1-v)
  let Z := 2^(a-b)
  let W := 2^(b-v+1)
  have lt := Nat.pow_le_pow_right (by decide : 0<2) (show a+1≤j by omega)
  rw [pow_succ'] at lt
  have yz : W*Z=Y := by
    unfold W Z Y
    rw [←pow_add,show b-v+1+(a-b)=a+1-v by omega]
  have dvd : 2*Y∣2^j-2*2^a := by
    unfold Y
    rw [←pow_succ',←pow_succ']
    exact Nat.dvd_sub (pow_dvd_pow 2 (by omega)) (pow_dvd_pow 2 (by omega))
  obtain ⟨y,eq⟩ := dvd
  have rel : W*(2*y+1)*Z=2^j-2*2^a+Y := by rw [eq,←yz];ring
  change 2*2^a+Z≤D+Y at lo
  change D+Y<2*2^a+2*Z at hi
  exact lantana_run (i:=a-b) (l:=b-v) (y:=y) legal
    (hlsPrior_lantana_div (Z:=Z) (W:=W*(2*y+1)) (by unfold Z;positivity) (by omega) (by omega))

#print axioms hlsPrior_lantana_div
#print axioms hlsPrior_lantana_gap

end FiveSeedForest
end

section
-- lantana/LantanaParent.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hlsPrior_lantana_parent (legal : Ivy (d-1)) (dp : 0<d) (sum : d+D=2^j)
    (room : a<j) (start : 1≤b) (stop : b≤a)
    (lo : 2^b*2^a+2^a≤2^b*D)
    (hi : 2^b*D<2^b*2^a+2*2^a) : b%4=1 := by
  have eq : 2^b*2^(a-b)=2^a := by rw [←pow_add,Nat.add_sub_of_le stop]
  have pos : 0<2^b := by positivity
  have l : 2^a+2^(a-b)≤D := by
    apply le_of_mul_le_mul_left _ pos
    rwa [mul_add,eq]
  have h : D<2^a+2*2^(a-b) := by
    apply lt_of_mul_lt_mul_left _ pos.le
    rwa [mul_add,mul_left_comm (2^b) 2,eq]
  have := hlsPrior_lantana_gap (v:=1) legal dp sum room le_rfl start stop (by simp;omega) (by simp;omega)
  omega

theorem hlsPrior_lantana_interval (legal : Ivy (d-1)) (dp : 0<d) (sum : d+D=2^j)
    (room : a<j) (large : 4≤a) :
    16*D<17*2^a ∨ 3*2^a≤2*D := by
  by_contra! no
  have rule := fun b => hlsPrior_lantana_parent (b:=b) legal dp sum room
  have h₂ := rule 2 (by decide) (by omega)
  have h₃ := rule 3 (by decide) (by omega)
  have h₄ := rule 4 (by decide) (by omega)
  omega

#print axioms hlsPrior_lantana_parent
#print axioms hlsPrior_lantana_interval

end FiveSeedForest
end

section
-- lantana/LantanaLow.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hlsPrior_lantana_low (legal : Ivy (d-1)) (L : ℕ) (pos : 1≤L)
    (hit : d ≡ 1+2^(L+2)*(2^L-1) [MOD 2^(L+2+(L+2))]) : L%4=0 := by
  let V := 2^(L+2)
  have vp : 0<V := by unfold V;positivity
  have lt : 2^L<V := Nat.pow_lt_pow_right (by decide : 1<2) (by omega)
  have lp : 1<2^L := one_lt_pow₀ (by decide) (by omega)
  have sm : 1+V*(2^L-1)<V*V := by
    have := Nat.mul_le_mul_left V (show 2^L-1+1≤V by omega)
    rw [mul_add,mul_one] at this
    omega
  rw [pow_add 2 (L+2)] at hit
  change d%(V*V)=(1+V*(2^L-1))%(V*V) at hit
  rw [Nat.mod_eq_of_lt sm] at hit
  let y := d/(V*V)
  have eq : d=1+V*(2^L-1)+(V*V)*y := by
    have := Nat.mod_add_div d (V*V)
    rw [hit] at this
    exact this.symm
  have cut : (d-1)/2^(L+1)+2=2^(L+1)*(2*(2*y)+1) := by
    have link : d-1=V*(2^L-1+V*y) := by rw [eq,add_assoc,Nat.add_sub_cancel_left,mul_assoc,←mul_add]
    rw [link,show V=2^(L+1)*2 by unfold V;rw [pow_succ],mul_assoc,Nat.mul_div_cancel_left _ (by positivity)]
    rw [pow_succ]
    nlinarith only [Nat.sub_add_cancel (show 1≤2^L by omega)]
  exact lantana_run legal cut

#print axioms hlsPrior_lantana_low

end FiveSeedForest
end

section
-- lantana/LantanaUnique.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hlsPrior_lantana_root (H : NettleUpper e d f a j h q)
    (shape : q=2^(j-a)+(1+2^v*x)) (pos : 1≤v)
    (room : v+v≤j) (depth : v≤j-a) :
    d ≡ 1+2^v*x [MOD 2^(v+v)] := by
  let Z := 1+2^v*x
  have ox : Z%2=1 := by
    have : 2∣2^v*x := dvd_mul_of_dvd_left (pow_dvd_pow 2 pos) _
    unfold Z
    omega
  have rel : Z*q=Z^2+2^(j-a)+2^(j-a+v)*x := by
    unfold Z
    rw [shape,pow_add]
    ring
  have dv := pow_dvd_pow 2 (show v+v≤j-a+v by omega)
  have other : Z^2+2^(j-a) ≡ Z*q [MOD 2^(v+v)] := by
    rw [rel]
    simpa only [add_zero] using ((Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left dv x)).add_left (Z^2+2^(j-a))).symm
  exact nettle_unique H.small H.odd H.oq ox (H.main.of_dvd (pow_dvd_pow 2 room)) other

theorem hlsPrior_lantana_upper (H : NettleUpper e d f a j h q) (legal : Ivy (d-1))
    (shape : q=2^(j-a)+(2^v-1)^2) (start : 2≤v)
    (room : v+1+(v+1)≤j) (depth : v+1≤j-a) : (v-1)%4=0 := by
  have id : (2^v-1)^2=1+2^(v+1)*(2^(v-1)-1) := by
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show 1≤v by omega)
    rw [show v=l+1 by omega]
    rw [Nat.add_sub_cancel,pow_succ 2 (l+1),pow_succ 2 l]
    have p := Nat.sub_add_cancel (show 1≤2^l from (show 0<2^l by positivity))
    have t := Nat.sub_add_cancel (show 1≤2^l*2 by omega)
    nlinarith only [t,congrArg (· ^ 2) t,congrArg ((2^l*2*2)*·) p]
  rw [id] at shape
  have r := hlsPrior_lantana_root H shape (by omega) room depth
  apply hlsPrior_lantana_low legal _ (by omega)
  rwa [show v-1+2=v+1 by omega]

#print axioms hlsPrior_lantana_root
#print axioms hlsPrior_lantana_upper

end FiveSeedForest
end

section
-- lantana/LantanaBand.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hlsPrior_lantana_middle (H : LantanaBand d j a D k q)
    (lo : 3*2^k+2≤2*q) (hi : 4*q≤9*2^k) : False := by
  rcases hlsPrior_lantana_interval H.legal H.pos H.sum H.room H.large with small|big
  · have cmp : 2*D^2≤3*(2^a)^2 := by
      nlinarith only [Nat.pow_le_pow_left small.le 2,Nat.zero_le ((2^a)^2)]
    nlinarith only [H.above,Nat.mul_le_mul_left (2^k) cmp,Nat.mul_le_mul_right ((2^a)^2) lo]
  have cmp := Nat.pow_le_pow_left big 2
  nlinarith only [H.below,Nat.mul_le_mul_left (2^k) cmp,Nat.mul_le_mul_right ((2^a)^2) hi]

#print axioms hlsPrior_lantana_middle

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

theorem hlsPrior_myrtle_half (pp : p.Prime) (rp : r.Prime) (op : Odd p) (oq : Odd r)
    (fac : e=p*r) (gap : r=p+g) :
    2^(e/2) ≡ 2^(g/2) [MOD p] ∧ 2^(e/2+g/2) ≡ 1 [MOD r] := by
  have po := Nat.odd_iff.mp op
  have ro := Nat.odd_iff.mp oq
  have eo := Nat.odd_iff.mp (show Odd e by rw [fac];exact op.mul oq)
  have left : e/2=(p-1)*((r+1)/2)+g/2 := by
    have hp : p-1+1=p := Nat.sub_add_cancel pp.pos
    have hr : (r+1)/2*2=r+1 := by omega
    nlinarith only [congrArg (· * (r+1)) hp,congrArg ((p-1)*·) hr,fac,gap,
      show e/2*2+1=e by omega,show g/2*2=g by omega]
  have right : e/2+g/2=(r-1)*((p+1)/2) := by
    have hr : r-1+1=r := Nat.sub_add_cancel rp.pos
    have hp : (p+1)/2*2=p+1 := by omega
    nlinarith only [congrArg (· * (p+1)) hr,congrArg ((r-1)*·) hp,fac,gap,
      show e/2*2+1=e by omega,show g/2*2=g by omega]
  constructor
  · have fer := Nat.ModEq.pow_card_sub_one_eq_one pp (Nat.coprime_two_left.mpr op)
    rw [left,pow_add,pow_mul]
    simpa using (fer.pow ((r+1)/2)).mul_right (2^(g/2))
  have fer := Nat.ModEq.pow_card_sub_one_eq_one rp (Nat.coprime_two_left.mpr oq)
  rw [right,pow_mul]
  simpa using fer.pow ((p+1)/2)

#print axioms hlsPrior_myrtle_half

end FiveSeedForest
end

section
-- nerine/NerineBase.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hlsPrior_nerine_eight (odd : Odd p) : p^2%8=1 := by
  have := Nat.odd_iff.mp odd
  rw [sq,Nat.mul_mod]
  rcases (show p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 by omega) with h|h|h|h <;>
    rw [h]

theorem hlsPrior_nerine_sign (pp : p.Prime) (odd : Odd p) (large : 361≤p^2) :
    2^(p^2/2) ≡ 1 [MOD 15*p] := by
  have first := hlsPrior_jade_one (hlsPrior_nerine_eight odd)
  have second := (hlsPrior_myrtle_half pp pp odd odd (sq p) (show p=p+0 by omega)).1
  rw [Nat.zero_div,pow_zero] at second
  have cop : Nat.Coprime 15 p := by
    apply (pp.coprime_iff_not_dvd.mpr _).symm
    intro dv
    have h := Nat.le_of_dvd (by decide : 0<15) dv
    have := Nat.pow_le_pow_left h 2
    omega
  exact (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨first,second⟩

theorem hlsPrior_nerine_far (odd : Odd p) (hm : x ≡ y [MOD 15*p])
    (he : x ≡ y [MOD 2^b]) (ne : x≠y) :
    x+2^b*(15*p)≤y ∨ y+2^b*(15*p)≤x := by
  have cop : Nat.Coprime (2^b) (15*p) :=
    (Nat.coprime_two_left.mpr ((show Odd (15:ℕ) by decide).mul odd)).pow_left _
  have hit := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨he,hm⟩
  rcases lt_or_gt_of_ne ne with l|l
  · obtain ⟨k,hk,eq⟩ := hlsPrior_jade_difference l hit
    have := Nat.mul_le_mul_left (2^b*(15*p)) hk
    left;omega
  obtain ⟨k,hk,eq⟩ := hlsPrior_jade_difference l hit.symm
  have := Nat.mul_le_mul_left (2^b*(15*p)) hk
  right;omega

#print axioms hlsPrior_nerine_eight
#print axioms hlsPrior_nerine_sign
#print axioms hlsPrior_nerine_far

end FiveSeedForest
end

section
-- nerine/NerineShape.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hlsPrior_nerine_shape (ou : u%2=1) (v : ℕ) (eq : u+1=2*v) :
    2^((u+3)/2)≤2*2^u ∧ 4∣2^((u+3)/2) ∧
    2^((u+3)/2) ≡ 2*2^u [MOD 8] ∧
    (2^((u+3)/2)+q=1+2^u+2*2^u → q=2^u+(2^v-1)^2) := by
  have le := Nat.pow_le_pow_right (by decide : 0<2) (show (u+3)/2≤u+1 by omega)
  rw [pow_succ'] at le
  refine ⟨le,pow_dvd_pow 2 (show 2≤(u+3)/2 by omega),?_,?_⟩
  · by_cases low : u=1
    · rw [low];decide
    have a : 8∣2^u := pow_dvd_pow 2 (show 3≤u by omega)
    have b : 8∣2^((u+3)/2) := pow_dvd_pow 2 (show 3≤(u+3)/2 by omega)
    unfold Nat.ModEq
    omega
  intro m
  have pw : 2*2^u=(2^v)^2 := by rw [←pow_succ',eq,mul_comm 2 v,pow_mul]
  rw [show (u+3)/2=v+1 by omega,pow_succ'] at m
  have add : 2^v-1+1=2^v := Nat.sub_add_cancel (show 1≤2^v from (show 0<2^v by positivity))
  nlinarith only [m,pw,add,congrArg (· ^ 2) add]

theorem hlsPrior_nerine_upper (H : NettleUpper e d f x j h q) (legal : Ivy (d-1))
    (ee : e%8=1) (oh : h%2=1) (ux : u=j-x) (ou : u%2=1)
    (room : u+3≤j) (sc : 2*k+4*h=e+u)
    (lo : 2^k<q) (hi : q≤2^(k+2)) :
    2^((u+3)/2)+q≠1+2^u+2*2^u := by
  intro eq
  let v := (u+1)/2
  have form := (hlsPrior_nerine_shape (q:=q) ou v (by unfold v;omega)).2.2.2 eq
  have res : v%4=1 := by
    by_cases low : v=1
    · omega
    rw [ux] at form
    have := hlsPrior_lantana_upper H legal form (by unfold v;omega) (by unfold v;omega) (by unfold v;omega)
    unfold v at *
    omega
  have v2 : 2^((u+3)/2)≤2*2^u := (hlsPrior_nerine_shape (q:=q) ou v (by unfold v;omega)).1
  have a := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (show 2^u<2^(k+2) by omega)
  have b := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (show 2^k<2^(u+2) by
      rw [pow_add]
      have nn : 0<2^((u+3)/2) := by positivity
      have : 1<2^u := one_lt_pow₀ (by decide) (by omega)
      omega)
  unfold v at res
  omega

#print axioms hlsPrior_nerine_shape
#print axioms hlsPrior_nerine_upper

end FiveSeedForest
end

section
-- nerine/NerinePartner.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hlsPrior_nerine_partner (H : KalmiaSide e d j h u q C) (pp : p.Prime) (op : Odd p)
    (fac : e=p^2) (large : 361≤e) (dv : 120*e∣d-1) :
    2^((u+3)/2)+q ≡ 1+2^u+2*C [MOD 15*p] ∧ q ≡ 1+2^u [MOD 8] := by
  have dp := (kalmia_limit H).1
  have ed : Odd e := by rw [fac,sq];exact op.mul op
  have md : d ≡ 1 [MOD 120*e] := ((Nat.modEq_iff_dvd' dp).mpr dv).symm
  have sub : 15*p∣120*e := mul_dvd_mul (by decide) (by rw [fac,sq];exact dvd_mul_right _ _)
  have sign : 2^(e/2) ≡ 1 [MOD 15*p] := by rw [fac] at large ⊢;exact hlsPrior_nerine_sign pp op large
  have main := hlsPrior_kalmia_pos H ed (show Odd 1 by decide) (mul_one e).symm (md.of_dvd sub) sign
  norm_num at main
  exact ⟨main,kalmia_eight H ed (by omega) (jade_small_mod dv dp).2.2⟩

theorem hlsPrior_nerine_lower (op : Odd p) (ou : u%2=1)
    (md : 2^((u+3)/2)+q ≡ 1+2^u+2*1 [MOD 15*p]) (eight : q ≡ 1+2^u [MOD 8]) :
    30*p≤q ∨ 30*p≤2^u := by
  have vv : 4∣2^((u+3)/2) := pow_dvd_pow 2 (show 2≤(u+3)/2 by omega)
  have vlow : 4≤2^((u+3)/2) := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤(u+3)/2 by omega)
  have vhi : 2^((u+3)/2)≤2^u+3 := by
    by_cases h : u=1
    · rw [h];decide
    exact (Nat.pow_le_pow_right (by decide : 0<2) (show (u+3)/2≤u by omega)).trans (by omega)
  unfold Nat.ModEq at eight
  have hit := hlsPrior_nerine_far (b:=1) op md (by unfold Nat.ModEq;omega) (by omega)
  omega

#print axioms hlsPrior_nerine_partner
#print axioms hlsPrior_nerine_lower

end FiveSeedForest
end

section
-- nerine/NerineDistance.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hlsPrior_nerine_distance (H : KalmiaSide e d j h u q C)
    (pp : p.Prime) (op : Odd p) (fac : e=p^2) (large : 361≤e) (dv : 120*e∣d-1)
    (legal : Ivy (d-1)) (oh : h%2=1) (ou : u%2=1)
    (room : u+3≤j) (sc : 2*k+4*h=e+u)
    (lo : 2^k<q) (hi : q≤2^(k+2)) :
    (30*p≤q ∨ 30*p≤2^u) ∧ (e<2*j → 40*p≤q ∨ 40*p≤2^u) := by
  obtain ⟨md,eight⟩ := hlsPrior_nerine_partner H pp op fac large dv
  rcases H with ⟨rfl,H⟩|⟨rfl,f,x,ux,H⟩
  · have := H.split
    exact ⟨hlsPrior_nerine_lower op ou md eight,by omega⟩
  have ee : e%8=1 := by rw [fac];exact hlsPrior_nerine_eight op
  have ne := hlsPrior_nerine_upper H legal ee oh ux ou room sc lo hi
  obtain ⟨small,_,same,_⟩ := hlsPrior_nerine_shape (q:=q) ou ((u+1)/2) (by omega)
  have both : 2^((u+3)/2)+q ≡ 1+2^u+2*2^u [MOD 8] := by
    rw [add_comm _ q];exact eight.add same
  have hit := hlsPrior_nerine_far (b:=3) op md both ne
  have pos : 0<2^((u+3)/2) := by positivity
  omega

#print axioms hlsPrior_nerine_distance

end FiveSeedForest
end

section
-- nerine/NerinePeriod.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem hlsPrior_nerine_period (odd : Odd e) (dv : d∣2^e+1)
    (near : 2^j<2*d) (large : 361≤e) (close : 32*elmDistance e (2*j)<e) :
    orderOf (-2 : ZMod d)=e := by
  let k := orderOf (-2 : ZMod d)
  have ke : k∣e := index_order odd dv
  have ko := odd.of_dvd_nat ke
  have hit : d∣2^k+1 := by
    have pow : (-2 : ZMod d)^k=1 := pow_orderOf_eq_one _
    rw [ko.neg_pow] at pow
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -pow
  change k=e
  by_contra no
  obtain ⟨r,eq⟩ := ke
  have ro := Nat.odd_iff.mp (odd.of_dvd_nat (show r∣e from eq ▸ dvd_mul_left _ _))
  have three : 3≤r := by
    by_contra! low
    rw [show r=1 by omega,mul_one] at eq
    omega
  have third : 3*k≤e := by rw [eq,mul_comm];exact Nat.mul_le_mul_left _ three
  unfold elmDistance at close
  have bound := Nat.pow_le_pow_right (by decide : 0<2) (show k+2≤j by omega)
  rw [pow_add] at bound
  have one : 0<2^k := by positivity
  have := Nat.le_of_dvd (by omega : 0<2^k+1) hit
  omega

#print axioms hlsPrior_nerine_period

end FiveSeedForest
end

section
-- nerine/NerineSingle.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hlsPrior_nerine_residue (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (prime : ∀p∈F.nodes,Nat.Prime p) (single : ∀p∈F.leaves,p=m)
    (odd : Odd e) (res : e%6=1) (five : ¬5∣e)
    (dvd : F.value∣2^e+1) (large : 361≤e)
    (width : elmDistance e (2*F.width)≤Nat.log 2 e+3) :
    Ivy (F.value-1) ∧ 120*e∣F.value-1 := by
  have big := nettle_value_large F mm least
  have dp := prime _ (nettle_path F mm single big).1
  have path := wattle_path F prime mm single big odd dvd
  have mod := camellia_mod path
  have ne : F.value≠2 := by omega
  have := violet_eight dp ne odd dvd
  have one : 120∣F.value-1 := by omega
  have grow := (nerine_growth large).2
  have near := (nettle_interval F mm least rfl rfl rfl).2.2.2.2
  have period := hlsPrior_nerine_period odd dvd near large (by omega)
  have two := camellia_root dp ne odd period
  have cop : Nat.Coprime 120 e := by
    rw [show 120=2^3*3*5 by decide,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left,
      Nat.coprime_pow_left_iff (by decide : 0<3)]
    exact ⟨⟨Nat.prime_two.coprime_iff_not_dvd.mpr (by omega),
      Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)⟩,
      Nat.prime_five.coprime_iff_not_dvd.mpr five⟩
  exact ⟨wattle_ivy path,cop.mul_dvd_of_dvd_of_dvd one (dvd_trans (dvd_mul_left e 2) two)⟩

#print axioms hlsPrior_nerine_residue

end FiveSeedForest
end

section
-- nerine/NerineScale.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hlsPrior_nerine_scale (H : KalmiaSide e d j h u q C) (legal : Ivy (d-1))
    (res : d%8=1) (near : (2^j-d)*2^h≤2*2^j)
    (large : 361≤e) (height : 4*h≤e+1)
    (gap : e+4-4*h≤Nat.log 2 e+10) (width : u≤Nat.log 2 e+3)
    (distance : u=elmDistance e (2*j)) (sc : 2*k+4*h=e+u) :
    u+3≤j ∧ 2^k<q ∧ q≤2^(k+2) := by
  obtain ⟨_,grow⟩ := nerine_growth large
  unfold elmDistance at distance
  have ksmall : k≤Nat.log 2 e+4 := by omega
  have lim := nerine_limit H sc ksmall
  have band := (lantana_frame (r:=7) (s:=Nat.log 2 e+11) H sc legal res near
    (by omega) (by omega) (by omega) lim le_rfl).1
  exact ⟨by omega,lantana_bound band⟩

#print axioms hlsPrior_nerine_scale

end FiveSeedForest
end

section
-- nerine/NerineMax.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hlsPrior_nerine_max (fac : e=p^2) (large : 0<e) (ht : 4*h≤e+1)
    (sc : 2*k+4*h=e+u) (hi : q≤2^(k+2))
    (dist : t*p≤q ∨ t*p≤2^u) (step : 2^b<t^2) :
    Nat.log 2 e+b+1≤max (2*u) (u+(e+4-4*h)) := by
  have scaled : 2^b*e<(t*p)^2 := by
    rw [mul_pow,←fac]
    exact Nat.mul_lt_mul_of_pos_right step large
  have lower := (Nat.mul_le_mul_left (2^b) (Nat.pow_log_le_self 2 large.ne')).trans_lt scaled
  rw [←pow_add,add_comm b] at lower
  have cmp : 2^(Nat.log 2 e+b)<2^max (2*u) (u+(e+4-4*h)) := by
    rcases dist with d|d
    · apply (lower.trans_le (Nat.pow_le_pow_left (d.trans hi) 2)).trans_le
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    apply (lower.trans_le (Nat.pow_le_pow_left d 2)).trans_le
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp cmp

#print axioms hlsPrior_nerine_max

end FiveSeedForest
end

section
-- nerine/NerinePrefix.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hlsPrior_nerine_cofactor (H : NettleUpper e d f x j h q)
    (legal : Ivy (d-1)) (ee : e%8=1) : f%15=3 := by
  have := nerine_fifteen legal
  have dp := H.big
  have dm : d%15=1 := by omega
  have r := congrArg (· % 15) H.df
  rw [Nat.mul_mod,dm,one_mul,Nat.mod_mod,Nat.add_mod,nerine_cycle e,show e%4=1 by omega] at r
  exact r

#print axioms hlsPrior_nerine_cofactor

end FiveSeedForest
end

section
-- nerine/NerineHigh.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hlsPrior_nerine_high (H : LantanaBand d j a D k q) (shape : j=a+h)
    (oh : h%2=1) (lo : 5*2^k+2≤2*q) (hi : q≤3*2^k) : False := by
  have lower : 25*2^a<16*D := by
    by_contra! bad
    have p : 0<2^k*(2^a)^2 := by positivity
    nlinarith only [H.above,Nat.mul_le_mul_right ((2^a)^2) lo,
      Nat.mul_le_mul_left (2^k) (Nat.pow_le_pow_left bad 2),p]
  have upper : 16*D<28*2^a := by
    by_contra! bad
    nlinarith only [H.below,Nat.mul_le_mul_right ((2^a)^2) hi,
      Nat.mul_le_mul_left (2^k) (Nat.pow_le_pow_left bad 2),Nat.zero_le (2^k*(2^a)^2)]
  let Z := 2^(a-4)
  have la := H.large
  have eq : 2^a=Z*16 := by
    unfold Z
    rw [show (16:ℕ)=2^4 by decide,←pow_add,Nat.sub_add_cancel la]
  have sum := H.sum
  rw [show j=h+4+(a-4) by omega,pow_add 2 (h+4)] at sum
  rw [eq] at lower upper
  change d+D=2^(h+4)*Z at sum
  have zp : 0<Z := by unfold Z;positivity
  obtain ⟨l,r⟩ := nerine_floor (d-1) zp
  rw [add_mul,one_mul] at r
  have dp := H.pos
  have lt : (d-1)/Z+25<2^(h+4) := by
    apply lt_of_mul_lt_mul_right _ zp.le
    rw [add_mul];omega
  have gt : 2^(h+4)<(d-1)/Z+29 := by
    apply lt_of_mul_lt_mul_right _ zp.le
    rw [add_mul];omega
  have pref := nerine_prefix H.legal (a-4)
  have rem := nerine_cycle (h+4)
  unfold Z at lt gt
  rcases (show (h+4)%4=1 ∨ (h+4)%4=3 by omega) with u|u <;> rw [u] at rem <;> omega

#print axioms hlsPrior_nerine_high

end FiveSeedForest
end

section
-- nerine/NerineRead.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hlsPrior_nerine_read (H : NettleUpper e d f x j h q)
    (legal : Ivy (d-1)) (ee : e%8=1)
    (split : j-x=i+c) (z : ℕ) (mod : 2^(x+1)%15=z) :
    let n := (q-1)/2^i
    let y := (d-1)/2^i
    (y+2^c*3)%15=(2^c*z+n)%15 ∧
      (y%15=0 ∨ y%15=1 ∨ y%15=3 ∨ y%15=7) := by
  intro n y
  have a := (show f ≡ 3 [MOD 15] from hlsPrior_nerine_cofactor H legal ee).mul_left (2^c)
  have b := (show 2^(x+1) ≡ z [MOD 15] by
    change 2^(x+1)%15=z%15
    rw [←mod,Nat.mod_mod]).mul_left (2^c)
  have sh := nerine_shift H split
  have start := a.symm.add_left y
  unfold y at start
  rw [sh] at start
  exact ⟨start.trans (b.add_right _),nerine_prefix legal i⟩

theorem hlsPrior_nerine_first (H : NettleUpper e d f x j h q)
    (legal : Ivy (d-1)) (ee : e%8=1)
    (mod : (x+1)%4=0 ∨ (x+1)%4=1) (le : q≤2^(j-x)) : False := by
  have h := hlsPrior_nerine_read H legal ee (i:=j-x) (c:=0) rfl _ (nerine_cycle (x+1))
  dsimp only at h
  rw [Nat.div_eq_of_lt (show q-1<2^(j-x) by have := H.oq;omega)] at h
  rcases mod with m|m <;> rw [m] at h <;> omega

#print axioms hlsPrior_nerine_read
#print axioms hlsPrior_nerine_first

end FiveSeedForest
end

section
-- nerine/NerineMiddle.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hlsPrior_nerine_middle (H : NettleUpper e d f x j h q)
    (band : LantanaBand d j (j-h) (2^j-d) k q) (ee : e%8=1)
    (split : j-x=k+1) (kp : 1≤k) (mod : (x+1)%4=2) : False := by
  have hit := hlsPrior_nerine_read H band.legal ee (i:=k-1) (c:=2) (by omega) _ (nerine_cycle (x+1))
  dsimp only at hit
  rw [mod] at hit
  obtain ⟨lo,hi⟩ := lantana_bound band
  have eq : 2^k=2*2^(k-1) := by rw [←pow_succ',Nat.sub_add_cancel kp]
  rw [pow_add,eq] at hi
  rw [eq] at lo
  have zp : 0<2^(k-1) := by positivity
  have nl : 2≤(q-1)/2^(k-1) := (Nat.le_div_iff_mul_le zp).mpr (by omega)
  have nh : (q-1)/2^(k-1)<8 := (Nat.div_lt_iff_lt_mul zp).mpr (by omega)
  have nq : (q-1)/2^(k-1)=3 := by omega
  obtain ⟨l,r⟩ := nerine_floor (q-1) zp
  rw [nq] at l r
  exact hlsPrior_lantana_middle band (by rw [eq];omega) (by rw [eq];omega)

theorem hlsPrior_nerine_last (H : NettleUpper e d f x j h q)
    (band : LantanaBand d j (j-h) (2^j-d) k q) (ee : e%8=1)
    (split : j-x=k) (kp : 1≤k) (mod : (x+1)%4=3) (oh : h%2=1) : False := by
  have top := hlsPrior_nerine_read H band.legal ee (i:=k) (c:=0) (by omega) _ (nerine_cycle (x+1))
  have hit := hlsPrior_nerine_read H band.legal ee (i:=k-1) (c:=1) (by omega) _ (nerine_cycle (x+1))
  dsimp only at top hit
  rw [mod] at top hit
  obtain ⟨lo,hi⟩ := lantana_bound band
  rw [pow_add] at hi
  have zp : 0<2^k := by positivity
  have nl : 1≤(q-1)/2^k := (Nat.le_div_iff_mul_le zp).mpr (by omega)
  have nh : (q-1)/2^k<4 := (Nat.div_lt_iff_lt_mul zp).mpr (by omega)
  have nq : (q-1)/2^k=2 := by omega
  have eq : 2^k=2^(k-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel kp]
  rw [eq,←Nat.div_div_eq_div_mul] at nq
  have nq' : (q-1)/2^(k-1)=5 := by omega
  obtain ⟨l,r⟩ := nerine_floor (q-1) (show 0<2^(k-1) by positivity)
  rw [nq'] at l r
  exact hlsPrior_nerine_high band (Nat.sub_add_cancel H.hc).symm oh (by rw [eq];omega) (by rw [eq];omega)

#print axioms hlsPrior_nerine_middle
#print axioms hlsPrior_nerine_last

end FiveSeedForest
end

section
-- nerine/NerineWide.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hlsPrior_nerine_wide (H : NettleUpper e d f x j h q)
    (band : LantanaBand d j (j-h) (2^j-d) k q) (ee : e%8=1)
    (oh : h%2=1) (scale : 2*k+4*h=e+(j-x)) (ht : 4*h≤e+1)
    (up : j-x≤e+4-4*h+2) : j-x+6≤e+4-4*h := by
  have split := H.split
  have lt := H.lt
  obtain ⟨lo,hi⟩ := lantana_bound band
  by_contra! bad
  rcases (show j-x=k ∨ j-x=k+1 ∨ (k+2≤j-x ∧ j-x≤k+3) by omega) with r|r|r
  · exact hlsPrior_nerine_last H band ee r (by omega) (by omega) oh
  · exact hlsPrior_nerine_middle H band ee r (by omega) (by omega)
  exact hlsPrior_nerine_first H band.legal ee (by omega)
    (hi.trans (Nat.pow_le_pow_right (by decide) r.1))

#print axioms hlsPrior_nerine_wide

end FiveSeedForest
end

section
-- nerine/NerineGain.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hlsPrior_nerine_gain (W : NettleUpper e d f x j h q)
    (pp : p.Prime) (op : Odd p) (fac : e=p^2) (large : 361≤e) (dv : 120*e∣d-1)
    (legal : Ivy (d-1)) (oh : h%2=1) (ou : u%2=1) (ux : u=j-x)
    (room : u+3≤j) (sc : 2*k+4*h=e+u)
    (lo : 2^k<q) (hi : q≤2^(k+2)) : 120*p≤q ∨ 40*p≤2^u := by
  have H : KalmiaSide e d j h u q (2^u) := Or.inr ⟨rfl,f,x,ux,W⟩
  obtain ⟨md,eight⟩ := hlsPrior_nerine_partner H pp op fac large dv
  have ee : e%8=1 := by rw [fac];exact hlsPrior_nerine_eight op
  have ne := hlsPrior_nerine_upper W legal ee oh ux ou room sc lo hi
  obtain ⟨small,_,same,_⟩ := hlsPrior_nerine_shape (q:=q) ou ((u+1)/2) (by omega)
  have both : 2^((u+3)/2)+q ≡ 1+2^u+2*2^u [MOD 8] := by
    rw [add_comm _ q];exact eight.add same
  have hit := hlsPrior_nerine_far (b:=3) op md both ne
  have pos : 0<2^((u+3)/2) := by positivity
  omega

theorem hlsPrior_nerine_power (fac : e=p^2) (large : 0<e) (step : t*p≤2^x)
    (lt : 2^b<t^2) : Nat.log 2 e+b+1≤2*x := by
  have scaled : 2^b*e<(t*p)^2 := by rw [mul_pow,←fac];exact Nat.mul_lt_mul_of_pos_right lt large
  have low := ((Nat.mul_le_mul_left (2^b) (Nat.pow_log_le_self 2 large.ne')).trans_lt
    scaled).trans_le (Nat.pow_le_pow_left step 2)
  rw [←pow_add,add_comm b,←pow_mul,mul_comm x 2] at low
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp low

#print axioms hlsPrior_nerine_gain
#print axioms hlsPrior_nerine_power

end FiveSeedForest
end

section
-- nerine/NerineExtra.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hlsPrior_nerine_four (H : NettleUpper e d f x j h q)
    (res : d%8=1) (large : 2≤e) : f%4=1 := by
  have dm : d%4=1 := by omega
  have dv : 4∣2^e := pow_dvd_pow 2 large
  have r := congrArg (· % 4) H.df
  rw [Nat.mul_mod,dm,one_mul,Nat.mod_mod,Nat.add_mod,Nat.mod_eq_zero_of_dvd dv] at r
  exact r

theorem hlsPrior_nerine_extra (H : NettleUpper e d f x j h q)
    (legal : Ivy (d-1)) (res : d%8=1) (ee : e%8=1)
    (mod : (x+1)%4=0) (ux : u=j-x)
    (lo : 2^(u+1)<q) (hi : q≤2^(u+1+2)) : False := by
  have hit := hlsPrior_nerine_read H legal ee (i:=u) (c:=0) (by omega) _ (nerine_cycle (x+1))
  dsimp only at hit
  rw [mod] at hit
  have mid := nerine_prefix legal (u+1)
  have next := nerine_prefix legal (u+2)
  rw [pow_add 2 u,←Nat.div_div_eq_div_mul] at mid next
  have split := H.split
  have lt := H.lt
  have four := hlsPrior_nerine_four H res (by omega)
  have xp : 4∣2^(x+1) := pow_dvd_pow 2 (show 2≤x+1 by omega)
  have shift := nerine_shift H (i:=u) (c:=0) (by omega)
  rw [pow_zero,one_mul,one_mul] at shift
  rw [pow_add,pow_succ] at hi
  rw [pow_succ] at lo
  have zp : 0<2^u := by positivity
  have nl : 2≤(q-1)/2^u := (Nat.le_div_iff_mul_le zp).mpr (by omega)
  have nh : (q-1)/2^u<8 := (Nat.div_lt_iff_lt_mul zp).mpr (by omega)
  have right : (d-1)/2^u%4+1 ≡ (q-1)/2^u [MOD 4] := by
    change ((d-1)/2^u%4+1)%4=(q-1)/2^u%4
    omega
  change ((d-1)/2^u%4+1)%4=(q-1)/2^u%4 at right
  clear shift four xp
  omega

theorem hlsPrior_nerine_better (H : NettleUpper e d f x j h q)
    (band : LantanaBand d j (j-h) (2^j-d) k q) (res : d%8=1) (ee : e%8=1)
    (oh : h%2=1) (scale : 2*k+4*h=e+(j-x)) (ht : 4*h≤e+1)
    (up : j-x≤e+4-4*h+2) : j-x+8≤e+4-4*h := by
  have prev := hlsPrior_nerine_wide H band ee oh scale ht up
  have split := H.split
  have lt := H.lt
  by_contra! bad
  obtain ⟨lo,hi⟩ := lantana_bound band
  rw [show k=j-x+1 by omega] at lo hi
  exact hlsPrior_nerine_extra H band.legal res ee (by omega) rfl lo hi

#print axioms hlsPrior_nerine_four
#print axioms hlsPrior_nerine_extra
#print axioms hlsPrior_nerine_better

end FiveSeedForest
end

section
-- nerine/NerineForest.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hlsPrior_nerine_forest (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (prime : ∀p∈F.nodes,Nat.Prime p) (odd : Odd e) (res : e%6=1) (five : ¬5∣e)
    (dvd : F.value∣2^e+1) (large : 361≤e) (pp : p.Prime) (fac : e=p^2)
    (oh : F.cost m%2=1) (height : 4*F.cost m≤e+1)
    (gap : e+4-4*F.cost m≤Nat.log 2 e+10)
    (width : elmDistance e (2*F.width)≤Nat.log 2 e+3) :
    let u := elmDistance e (2*F.width)
    let g := e+4-4*F.cost m
    Nat.log 2 e+10≤max (2*u) (u+g) ∧
    (e<2*F.width → Nat.log 2 e+11≤max (2*u) (u+g) ∧ 8*F.cost m+Nat.log 2 e+14≤2*e ∧
      u+8≤g ∧ Nat.log 2 e+14≤u+g) := by
  intro u g
  have op : Odd p := pp.odd_of_ne_two (by intro eq;rw [eq] at fac;omega)
  have ou : u%2=1 := by unfold u elmDistance;omega
  let k := (e+u)/2-2*F.cost m
  have sc : 2*k+4*F.cost m=e+u := by unfold k;omega
  have single := nerine_single F mm least odd dvd large gap
  obtain ⟨legal,dv⟩ := hlsPrior_nerine_residue F mm least prime single odd res five dvd large width
  have eight := (jade_small_mod dv (show 0<F.value by have := nettle_value_large F mm least;omega)).2.2
  obtain ⟨q,C,H⟩ := kalmia_index F mm least odd dvd
  obtain ⟨room,lo,hi⟩ := hlsPrior_nerine_scale H legal eight (sage_single F mm least single)
    large height gap width rfl sc
  obtain ⟨a,b⟩ := hlsPrior_nerine_distance H pp op fac large dv legal oh ou room sc lo hi
  refine ⟨hlsPrior_nerine_max (b:=9) fac (by omega) height sc hi a (by decide),?_⟩
  intro side
  refine ⟨hlsPrior_nerine_max (b:=10) fac (by omega) height sc hi (b side) (by decide),?_⟩
  have ee : e%8=1 := by rw [fac];exact hlsPrior_nerine_eight op
  have up : u≤g+2 := (gardenia_wide F mm least odd dvd single side).1
  have gr := (nerine_growth large).2
  have wu : u≤Nat.log 2 e+3 := width
  have ku : k≤Nat.log 2 e+4 := by omega
  have lim := nerine_limit H sc ku
  have dist : u=elmDistance e (2*F.width) := rfl
  unfold elmDistance at dist
  have band := (lantana_frame (r:=7) (s:=Nat.log 2 e+11) H sc legal eight
    (sage_single F mm least single) (by omega) (by omega) (by omega) lim le_rfl).1
  change KalmiaSide e F.value F.width (F.cost m) u q C at H
  rcases H with ⟨_,L⟩|⟨_,f,x,ux,W⟩
  · have := L.split;omega
  have wide : u+8≤g := by
    rw [ux] at sc up ⊢
    exact hlsPrior_nerine_better W band eight ee oh sc height up
  rcases hlsPrior_nerine_gain W pp op fac large dv legal oh ou ux room sc lo hi with qbig|bbig
  · have := hlsPrior_nerine_power (b:=13) fac (by omega) (qbig.trans hi) (by decide)
    unfold g at wide ⊢;omega
  have := hlsPrior_nerine_power (b:=10) fac (by omega) bbig (by decide)
  unfold g at wide ⊢;omega

#print axioms hlsPrior_nerine_forest

end FiveSeedForest
end

section
-- nerine/NerineMixed.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hlsPrior_nerine_mixed (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (prime : ∀p∈F.nodes,Nat.Prime p) (odd : Odd e) (res : e%6=1) (five : ¬5∣e)
    (dvd : F.value∣2^e+1) (large : 361≤e) (pp : p.Prime) (fac : e=p^2)
    (oh : F.cost m%2=1) (height : 4*F.cost m≤e+1) (no17 : e+4-4*F.cost m≠17) :
    let u := elmDistance e (2*F.width)
    let g := e+4-4*F.cost m
    let s := Nat.log 2 e
    s+10≤max (2*u) (u+g) ∧
    (e<2*F.width → s+11≤max (2*u) (u+g) ∧ 8*F.cost m+s+14≤2*e ∧
      (g≤s+1 → u+8≤g ∧ s+14≤u+g)) := by
  intro u g s
  have base : 8≤s := (nerine_growth large).1
  have op : Odd p := pp.odd_of_ne_two (by intro eq;rw [eq] at fac;omega)
  have ee : e%8=1 := by rw [fac];exact hlsPrior_nerine_eight op
  have eqg : g=e+4-4*F.cost m := rfl
  by_cases gap : g≤s+10
  · by_cases width : u≤s+3
    · obtain ⟨first,more⟩ := hlsPrior_nerine_forest F mm least prime odd res five dvd large pp fac oh height gap width
      refine ⟨first,fun side => ?_⟩
      obtain ⟨a,b,c⟩ := more side
      exact ⟨a,b,fun _ => c⟩
    have up : e<2*F.width → u≤g+2 := fun high =>
      (gardenia_wide F mm least odd dvd (nerine_single F mm least odd dvd large gap) high).1
    have ou : u%2=1 := by unfold u elmDistance;omega
    have gg : g=9 ∨ 25≤g := by omega
    omega
  omega

#print axioms hlsPrior_nerine_mixed

end FiveSeedForest
end

section
-- nerine/NerineSmall.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hlsPrior_nerine_no17 (res : e%6=1) (five : ¬5∣e) (hp : h.Prime) : e+4-4*h≠17 := by
  intro eq
  have dvd : 3∣h := by omega
  rcases (Nat.dvd_prime hp).mp dvd with eq|eq <;> omega

theorem hlsPrior_nerine_small (pp : p.Prime) (sm : p^2<361) (fac : e=p^2) (res : e%6=1)
    (five : ¬5∣e) (oh : h%2=1) (ht : 4*h≤e+1) (hp : h.Prime)
    (mers : (2^h-1).Prime) : 25≤e+4-4*h := by
  have op : Odd p := pp.odd_of_ne_two (by intro eq;rw [eq] at fac;omega)
  have ee : e%8=1 := by rw [fac];exact hlsPrior_nerine_eight op
  have no17 := hlsPrior_nerine_no17 res five hp
  by_contra! bad
  have gap : e+4-4*h=9 := by omega
  have small : p≤18 := by
    by_contra! hi
    have := Nat.pow_le_pow_left (show 19≤p by omega) 2
    omega
  have options : p=7 ∨ p=11 ∨ p=13 ∨ p=17 := by
    interval_cases p <;> norm_num at fac <;> omega
  have choices : h=11 ∨ h=29 ∨ h=41 ∨ h=71 := by
    rcases options with r|r|r|r <;> rw [r] at fac <;> omega
  have reject (l N : ℕ) (dv : l∣N) (lo : 1<l) (hi : l<N) (prime : Nat.Prime N) : False := by
    rcases (Nat.dvd_prime prime).mp dv with eq|eq <;> omega
  rcases choices with rfl|rfl|rfl|rfl
  · exact reject 23 (2^11-1) (by decide) (by decide) (by decide) mers
  · exact reject 233 (2^29-1) (by decide) (by decide) (by decide) mers
  · exact reject 13367 (2^41-1) (by decide) (by decide) (by decide) mers
  exact reject 228479 (2^71-1) (by decide) (by decide) (by decide) mers

#print axioms hlsPrior_nerine_no17
#print axioms hlsPrior_nerine_small

end FiveSeedForest
end

section
-- nerine/NerineData.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem hlsPrior_nerine_data {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let u := elmDistance e (2*j)
    let g := e+4-4*h
    let s := Nat.log 2 e
    s+10≤max (2*u) (u+g) ∧
    (e<2*j → s+11≤max (2*u) (u+g) ∧ 8*h+s+14≤2*e ∧
      (g≤s+1 → u+8≤g ∧ s+14≤u+g)) := by
  intro e j h u g s
  have res : e%6=1 := D.residue
  have odd : Odd e := Nat.odd_iff.mpr (by omega)
  have ht := fern_candidate D free
  obtain ⟨mers,hp,oddh⟩ := camellia_leaf D free
  have oh := Nat.odd_iff.mp oddh
  have five := no_five_index D
  have ep : e=p^2 := fac
  by_cases large : 361≤e
  · have no17 := hlsPrior_nerine_no17 res five hp
    obtain ⟨F,m,_,val,_,mm,least,prime,w,cost,_⟩ := camellia_decode D free
    have dvd : F.value∣2^e+1 := by rw [val];exact free.2.1
    rw [cost] at no17 ht oh
    have result := hlsPrior_nerine_mixed F mm least prime odd res five dvd large pp fac oh ht no17
    rw [←w,←cost] at result
    exact result
  have low : 25≤g := hlsPrior_nerine_small pp (by omega) ep res five oh ht hp mers
  have pow := Nat.pow_log_le_self 2 (show e≠0 by omega)
  have cap : s<9 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (show 2^(Nat.log 2 e)<2^9 by omega)
  unfold g at low ⊢
  omega

#print axioms hlsPrior_nerine_data

end FiveSeedForest
end

section
-- nerine/NerineFailure.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem hlsPrior_nerine_failure {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let u := elmDistance e (2*j)
    let g := e+4-4*h
    let s := Nat.log 2 e
    4*h+s≤e+15 ∨
      (17≤u ∧ (e<2*j → 2^61≤e ∧ 49≤g ∧ 27≤u ∧ u+8≤g ∧ s+14≤u+g)) := by
  intro e j h u g s
  by_cases good : 4*h+s≤e+15
  · exact Or.inl good
  obtain ⟨large,_,_,_,lo,cap,phase,_,_,_⟩ := (gardenia_data D free).resolve_left good
  change 3≤g at lo
  change g≤s-12 at cap
  change g%3≠2 at phase
  obtain ⟨base,more⟩ := hlsPrior_nerine_data D free pp fac
  change s+10≤max (2*u) (u+g) at base
  change 65536≤e at large
  have ep : e=p^2 := fac
  have op : Odd p := pp.odd_of_ne_two (by intro eq;rw [eq] at ep;omega)
  have ee : e%8=1 := by rw [ep];exact hlsPrior_nerine_eight op
  have oh : h%2=1 := Nat.odd_iff.mp (camellia_leaf D free).2.2
  have eqg : g=e+4-4*h := rfl
  have ou : u%2=1 := by unfold u elmDistance;omega
  right
  refine ⟨?_,?_⟩
  · have gap : 9≤g := by omega
    omega
  intro high
  obtain ⟨_,ht,special⟩ := more high
  change 8*h+s+14≤2*e at ht
  obtain ⟨wide,gain⟩ := special (show g≤s+1 by omega)
  change u+8≤g at wide
  change s+14≤u+g at gain
  have gap : 49≤g := by omega
  have size : 2^61≤e := (Nat.pow_le_pow_right (by decide : 0<2) (show 61≤s by omega)).trans
    (Nat.pow_log_le_self 2 (show e≠0 by omega))
  exact ⟨size,gap,by omega,wide,gain⟩

#print axioms hlsPrior_nerine_failure

end FiveSeedForest
end
