import HalesiaSharp

-- Earlier proofs that are absent from the selected imports.
-- Each name in this selection has the istPrior_ prefix to allow full imports.

section
-- nettle/NettleHeight.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem istPrior_nettle_log_single (H : NettleUpper e d f a c h q)
    (bd : 2^(c-a)<2*q) (lin : e≤8*q) (se : 2^s≤e) : 4*h+s≤e+14 := by
  have step : s+2*h<c+9 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    calc
      2^(s+2*h)=2^s*2^(2*h) := pow_add _ _ _
      _ ≤ (8*q)*2^(2*h) := Nat.mul_le_mul_right _ (se.trans lin)
      _ = 8*(q*2^(2*h)) := mul_assoc _ _ _
      _ < 8*2^(c+6) := Nat.mul_lt_mul_of_pos_left H.limit (by decide)
      _ = 2^(c+9) := by rw [show (8:ℕ)=2^3 by decide,←pow_add];congr 1;omega
  have := H.split
  have := nettle_power H bd
  omega

#print axioms istPrior_nettle_log_single

end FiveSeedForest
end

section
-- sorrel/SorrelOrder.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem istPrior_sorrel_index_order {q m : ℕ} (mo : Odd m) (dv : q∣2^m+1) : orderOf (-2:ZMod q)∣m := by
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at z
  apply orderOf_dvd_of_pow_eq_one
  rw [mo.neg_pow]
  linear_combination -z
theorem istPrior_sorrel_fir_order {a p : ℕ} (ap : a.Prime) (odd : Odd a) (pp : p.Prime)
    (hit : p∣2^a+1) (ne : p≠3) : a∣p-1 := by
  have p2 : p≠2 := by
    rintro rfl
    have := dvd_pow_self 2 ap.ne_zero
    omega
  let : Fact p.Prime := ⟨pp⟩
  have nz : (2 : ZMod p) ≠ 0 := by
    change ¬((2 : ℕ) : ZMod p) = 0
    rw [ZMod.natCast_eq_zero_iff]
    exact fun dv => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp dv)
  have ord : orderOf (-2:ZMod p)=a := by
    apply ((Nat.dvd_prime ap).mp (istPrior_sorrel_index_order odd hit)).resolve_left
    intro one
    have z := orderOf_eq_one_iff.mp one
    have dvd : p∣3 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      linear_combination -z
    exact ne ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp dvd)
  have dv := ZMod.orderOf_dvd_card_sub_one (neg_ne_zero.mpr nz)
  rw [ord] at dv
  exact dv

theorem istPrior_sorrel_mod (ep : e.Prime) (odd : Odd e) (dv : f∣2^e+1) (ne : ¬3∣f) :
    f ≡ 1 [MOD e] := by
  induction f using Nat.strong_induction_on with
  | h f ih =>
    by_cases one : f=1
    · rw [one]
    have pos : 0<f := Nat.pos_of_ne_zero (fun z => ne (z ▸ dvd_zero 3))
    have pp := Nat.minFac_prime one
    obtain ⟨g,fac⟩ := Nat.minFac_dvd f
    have dp : f.minFac∣f := Nat.minFac_dvd f
    have dg : g∣f := ⟨f.minFac,by rw [mul_comm];exact fac⟩
    have hit := istPrior_sorrel_fir_order ep odd pp (dp.trans dv) (fun eq => ne (eq ▸ dp))
    have pm : f.minFac ≡ 1 [MOD e] := ((Nat.modEq_iff_dvd' pp.one_lt.le).mpr hit).symm
    have gp : 0<g := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at fac;omega)
    have lt : g<f := by
      have := Nat.mul_lt_mul_of_pos_right pp.one_lt gp
      rw [one_mul] at this
      omega
    have gm := ih g lt (dg.trans dv) (fun h => ne (h.trans dg))
    calc
      f = f.minFac*g := fac
      _ ≡ 1 [MOD e] := by simpa only [mul_one] using pm.mul gm

theorem istPrior_sorrel_pair (ep : e.Prime) (odd : Odd e) (df : d*f=2^e+1) (ne : ¬3∣f) :
    d ≡ 3 [MOD e] ∧ f ≡ 1 [MOD e] := by
  have fm := istPrior_sorrel_mod ep odd (show f∣2^e+1 by rw [←df];exact dvd_mul_left _ _) ne
  have fer := Nat.ModEq.pow_card_sub_one_eq_one ep (Nat.coprime_two_left.mpr odd)
  have both : d*f ≡ 3 [MOD e] := by
    have z := (fer.mul_right 2).add_right 1
    rw [←pow_succ,Nat.sub_add_cancel ep.one_lt.le,one_mul] at z
    rw [df];exact z
  have dm := (fm.symm.mul_left d).trans both
  rw [mul_one] at dm
  exact ⟨dm,fm⟩

#print axioms istPrior_sorrel_index_order
#print axioms istPrior_sorrel_fir_order
#print axioms istPrior_sorrel_mod
#print axioms istPrior_sorrel_pair

end FiveSeedForest
end

section
-- oleander/OleanderSign.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def istPrior_OleanderValue (u q : ℕ) :=
  q=1+3*2^u+2^((u+3)/2) ∨ q+2^((u+3)/2)=1+3*2^u

theorem istPrior_oleander_sign (ep : e.Prime) (odd : Odd e) (split : e=a+c) (lt : a<c) :
    let v := (c-a+3)/2
    (2*2^c ≡ 2^v [MOD e]) ∨ (2*2^c+2^v ≡ 0 [MOD e]) := by
  intro v
  let : Fact e.Prime := ⟨ep⟩
  have parity := Nat.odd_iff.mp odd
  have ex : (c+1)*2=e-1+v*2 := by unfold v;omega
  have fer := Nat.ModEq.pow_card_sub_one_eq_one ep (Nat.coprime_two_left.mpr odd)
  have square : (2*2^c)^2 ≡ (2^v)^2 [MOD e] := by
    rw [←pow_succ',←pow_mul,ex,pow_add,pow_mul]
    simpa only [one_mul] using fer.mul_right ((2^v)^2)
  have cast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr square
  rw [Nat.cast_pow,Nat.cast_pow] at cast
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp cast with h|h
  · exact Or.inl ((ZMod.natCast_eq_natCast_iff _ _ _).mp h)
  right
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_add,h,neg_add_cancel,Nat.cast_zero]

theorem istPrior_oleander_exact (ep : e.Prime) (odd : Odd e) (split : e=a+c) (lt : a<c)
    (fit : x+2^((c-a+3)/2)<e) (small : q+2^((c-a+3)/2)<e)
    (hm : 2*2^c+q ≡ x [MOD e]) :
    q=x+2^((c-a+3)/2) ∨ q+2^((c-a+3)/2)=x := by
  let v := (c-a+3)/2
  rcases istPrior_oleander_sign ep odd split lt with pos|neg
  · have hit := (pos.symm.add_right q).trans hm
    right
    rw [add_comm] at hit
    exact hit.eq_of_lt_of_lt small ((Nat.le_add_right _ _).trans_lt fit)
  left
  have hit := hm.add_right (2^v)
  rw [add_right_comm] at hit
  have close := (neg.symm.add_right q).trans hit
  rw [zero_add] at close
  exact close.eq_of_lt_of_lt ((Nat.le_add_right _ _).trans_lt small) fit

theorem istPrior_oleander_limit (odd : u%2=1) :
    4∣2^((u+3)/2) ∧ 2^((u+3)/2)≤2^u+2 := by
  refine ⟨pow_dvd_pow 2 (show 2≤(u+3)/2 by omega),?_⟩
  by_cases one : u=1
  · rw [one];decide
  exact le_trans (Nat.pow_le_pow_right (by decide : 0<2) (show (u+3)/2≤u by omega))
    (Nat.le_add_right _ _)

#print axioms istPrior_oleander_sign
#print axioms istPrior_oleander_exact
#print axioms istPrior_oleander_limit

end FiveSeedForest
end

section
-- oleander/OleanderDigits.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def istPrior_OleanderDigit (u q : ℕ) : Prop :=
  ∃w x : ℕ,w≤5*u+12 ∧ x%2=1 ∧ x^2+2^u ≡ x*q [MOD 8*2^w] ∧ 2*2^w≤x ∧ x<3*2^w

theorem istPrior_oleander_small (nine : 9≤q) (val : istPrior_OleanderValue u q) (odd : u%2=1) (lt : u<7) :
    istPrior_OleanderDigit u q := by
  unfold istPrior_OleanderValue at val
  rcases (show u=1 ∨ u=3 ∨ u=5 by omega) with rfl|rfl|rfl
  · norm_num at val
    have : q=11 := by omega
    subst q
    exact ⟨9,1145,by decide⟩
  · norm_num at val
    rcases (show q=33 ∨ q=17 by omega) with rfl|rfl
    · exact ⟨9,1241,by decide⟩
    exact ⟨2,9,by decide⟩
  norm_num at val
  rcases (show q=113 ∨ q=81 by omega) with rfl|rfl
  · exact ⟨3,17,by decide⟩
  exact ⟨12,9777,by decide⟩

theorem istPrior_oleander_plus (le : 3≤s) (val : q=1+6*(2^s)^2+4*2^s) :
    istPrior_OleanderDigit (2*s+1) q := by
  have high := Nat.pow_le_pow_right (by decide : 0<2) le
  refine ⟨s+1,1+4*2^s,by omega,by omega,?_,by rw [pow_succ];omega,by rw [pow_succ];omega⟩
  obtain ⟨l,eq⟩ := (show 4∣2^s from pow_dvd_pow 2 (show 2≤s by omega))
  have step : 2^(2*s+1)=2*(2^s)^2 := by rw [pow_succ',mul_comm 2 s,pow_mul]
  have id : (1+4*2^s)*q=((1+4*2^s)^2+2^(2*s+1))+8*2^(s+1)*(l+24*l^2) := by
    rw [val,step,pow_succ 2 s,eq];ring
  rw [id]
  simp [Nat.ModEq]

#print axioms istPrior_oleander_small
#print axioms istPrior_oleander_plus

end FiveSeedForest
end

section
-- oleander/OleanderMinus.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem istPrior_oleander_minus_root (le : 8≤b) (dv : 8∣b) (val : q+4*b=1+6*b^2) :
    ∃x : ℕ,x%2=1 ∧ x^2+2*b^2 ≡ x*q [MOD 128*b^5] ∧ 32*b^5≤x ∧ x<48*b^5 := by
  obtain ⟨v,vb⟩ := Nat.exists_eq_add_of_le le
  let x := 1470689+932412*v+236356*v^2+29944*v^3+1896*v^4+48*v^5
  let y := 515557+267102*v+51828*v^2+4464*v^3+144*v^4
  refine ⟨x,by unfold x;omega,?_,?_,?_⟩
  · have id : x^2+2*b^2=x*q+128*b^5+16*b^6*y := by
      apply Nat.add_right_cancel (show _ + x*(4*b) = _ + x*(4*b) from ?_)
      rw [show x*q+128*b^5+16*b^6*y+x*(4*b)=x*(q+4*b)+128*b^5+16*b^6*y by ring,val,vb]
      unfold x y
      ring
    obtain ⟨l,hl⟩ := dv
    have fac : x^2+2*b^2=x*q+128*b^5*(1+l*y) := by rw [id,hl];ring
    rw [fac]
    simp [Nat.ModEq]
  · rw [vb]
    unfold x
    ring_nf
    omega
  rw [vb]
  unfold x
  ring_nf
  omega

theorem istPrior_oleander_minus (le : 3≤s) (val : q+4*2^s=1+6*(2^s)^2) :
    istPrior_OleanderDigit (2*s+1) q := by
  obtain ⟨x,odd,hit,lo,hi⟩ := istPrior_oleander_minus_root (Nat.pow_le_pow_right (by decide : 0<2) le)
    (pow_dvd_pow 2 le) val
  have step : 2^(2*s+1)=2*(2^s)^2 := by rw [pow_succ',mul_comm 2 s,pow_mul]
  have exp : 2^(s*5+4)=16*(2^s)^5 := by rw [pow_add,pow_mul,mul_comm];rfl
  refine ⟨s*5+4,x,by omega,odd,?_,?_,?_⟩
  · rw [exp,step,←mul_assoc]
    exact hit
  · rw [exp,←mul_assoc];exact lo
  rw [exp,←mul_assoc];exact hi

theorem istPrior_oleander_digit (nine : 9≤q) (val : istPrior_OleanderValue u q) (odd : u%2=1) : istPrior_OleanderDigit u q := by
  by_cases sm : u<7
  · exact istPrior_oleander_small nine val odd sm
  let s := u/2
  have le : 3≤s := by unfold s;omega
  have eq : u=2*s+1 := by unfold s;omega
  have step : 2^u=2*(2^s)^2 := by rw [eq,pow_succ',mul_comm 2 s,pow_mul]
  have tail : 2^((u+3)/2)=4*2^s := by rw [show (u+3)/2=2+s by omega,pow_add];rfl
  unfold istPrior_OleanderValue at val
  rw [step,tail] at val
  rw [eq]
  rcases val with plus|minus
  · exact istPrior_oleander_plus le (by omega)
  exact istPrior_oleander_minus le (by omega)

#print axioms istPrior_oleander_minus_root
#print axioms istPrior_oleander_minus
#print axioms istPrior_oleander_digit

end FiveSeedForest
end

section
-- oleander/OleanderValue.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem istPrior_oleander_value (H : NettleUpper e d f a c h q) (ep : e.Prime)
    (odd : Odd e) (ne : ¬3∣d) (bd : 2^(c-a)<2*q) (far : 8*q<e) :
    istPrior_OleanderValue (c-a) q ∧ (c-a)%2=1 := by
  have ou : (c-a)%2=1 := by
    have := Nat.odd_iff.mp odd
    have := H.split
    have := H.lt
    omega
  obtain ⟨fm,dm⟩ := istPrior_sorrel_pair ep odd ((mul_comm f d).trans H.df) ne
  have rel := dm.add (fm.mul_left (2^(c-a)))
  rw [H.ex,mul_comm _ 3] at rel
  have := (istPrior_oleander_limit ou).2
  have pos : 0<2^(c-a) := by positivity
  exact ⟨istPrior_oleander_exact ep odd H.split H.lt (by omega) (by omega) rel,ou⟩

theorem istPrior_oleander_nine (H : NettleUpper e d f a c h q)
    (val : istPrior_OleanderValue (c-a) q) (odd : (c-a)%2=1) : 9≤q := by
  unfold istPrior_OleanderValue at val
  by_cases one : c-a=1
  · rw [one] at val
    norm_num at val
    rcases val with hq|hq
    · omega
    have eq : q=3 := by omega
    have rel : 1^2+2^(c-a) ≡ 1*q [MOD 2^c] := by rw [one,eq];rfl
    have same := nettle_unique H.small H.odd H.oq (by decide) H.main rel
    have := same.eq_of_lt_of_lt H.below (H.big.trans H.below)
    have := H.big
    omega
  have pos : 0<2^((c-a+3)/2) := by positivity
  have := (istPrior_oleander_limit odd).2
  have := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤c-a by omega)
  omega

theorem istPrior_oleander_room (nine : 9≤q) (bd : 2^u<2*q) (far : 8*q<e)
    (split : e=a+c) (lt : a<c) : 5*u+15≤c := by
  by_cases sm : u≤4
  · omega
  have le : 4≤u := by omega
  have big : 4*u≤2^u := by
    clear sm bd
    induction u,le using Nat.le_induction with
    | base => decide
    | succ u hu ih => rw [pow_succ];omega
  omega

#print axioms istPrior_oleander_value
#print axioms istPrior_oleander_nine
#print axioms istPrior_oleander_room

end FiveSeedForest
end

section
-- oleander/OleanderPrefix.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem istPrior_oleander_forbidden (F : NettleForest) (path : ∀p∈F.nodes,(F.kids p).card≤1)
    (dm : d∈F.nodes) (same : d ≡ x [MOD 8*2^w]) (ox : x%2=1)
    (low : 2*2^w≤x) (high : x<3*2^w) : False := by
  let j := d/(8*2^w)
  have r : d%(8*2^w)=x := Eq.trans same (Nat.mod_eq_of_lt (by omega : x<8*2^w))
  have dec : d=8*2^w*j+x := by
    rw [←r,add_comm]
    exact (Nat.mod_add_div _ _).symm
  have fst : d=2^(w+3)*j+x := by rw [pow_add,mul_comm (2^w)];exact dec
  have one := nettle_prefix F path dm fst (by omega) (by rw [pow_add];omega)
  have snd : d=2^(w+1)*(4*j+1)+(x-2*2^w) := by
    rw [pow_succ,show 2^w*2*(4*j+1)=8*2^w*j+2*2^w by ring]
    omega
  have two := nettle_prefix F path dm snd (by omega) (by rw [pow_succ];omega)
  omega

theorem istPrior_oleander_linear (F : NettleForest) (path : ∀p∈F.nodes,(F.kids p).card≤1)
    (dm : d∈F.nodes) (H : NettleUpper e d f a c h q) (ep : e.Prime)
    (odd : Odd e) (bd : 2^(c-a)<2*q) : e≤8*q := by
  by_contra! far
  have ne : ¬3∣d := by have := F.residue d dm;omega
  obtain ⟨val,ou⟩ := istPrior_oleander_value H ep odd ne bd far
  have nine := istPrior_oleander_nine H val ou
  have room := istPrior_oleander_room nine bd far H.split H.lt
  obtain ⟨w,x,cap,ox,rel,lo,hi⟩ := istPrior_oleander_digit nine val ou
  have eq : 8*2^w=2^(w+3) := by rw [pow_add,mul_comm];rfl
  rw [eq] at rel
  have same := nettle_unique H.small H.odd H.oq ox
    (H.main.of_dvd (pow_dvd_pow 2 (by omega : w+3≤c))) rel
  rw [←eq] at same
  exact istPrior_oleander_forbidden F path dm same ox lo hi

#print axioms istPrior_oleander_forbidden
#print axioms istPrior_oleander_linear

end FiveSeedForest
end

section
-- oleander/OleanderHeight.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem istPrior_oleander_odd (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (ep : e.Prime) (dvd : F.value∣2^e+1) : Odd e := by
  rcases ep.eq_two_or_odd with rfl|odd
  · have dv : F.value∣5 := dvd
    have big := nettle_value_large F mm least
    have := nettle_value_three F
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp dv with one|five <;> omega
  exact Nat.odd_iff.mpr odd

theorem istPrior_oleander_height_pow (F : NettleForest) (mm : m∈F.nodes)
    (least : ∀p∈F.nodes,m≤p) (ep : e.Prime)
    (dvd : F.value∣2^e+1) (wide : e<2*F.width) (se : 2^s≤e) :
    4*F.cost m+s≤e+14 := by
  have odd := istPrior_oleander_odd F mm least ep dvd
  have three : 3∣2^e+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1
  have ne : ¬3∣F.value := by have := nettle_value_three F;omega
  have proper : F.value<2^e+1 := lt_of_le_of_ne (Nat.le_of_dvd (by positivity) dvd)
    (fun eq => ne (eq.symm ▸ three))
  obtain ⟨f,a,q,H⟩ := nettle_index F mm least dvd proper wide
  by_cases single : ∀p∈F.leaves,p=m
  · obtain ⟨dm,path⟩ := nettle_path F mm single H.big
    rw [←H.df] at three
    have div := (Nat.prime_three.dvd_mul.mp three).resolve_left ne
    have bd := nettle_bound F path dm H.ex H.lt div (by have := H.oq;omega) H.small
    exact istPrior_nettle_log_single H bd (istPrior_oleander_linear F path dm H ep odd bd) se
  push Not at single
  obtain ⟨p,pm,diff⟩ := single
  exact nettle_log_multi (nettle_multi F mm least rfl rfl rfl H pm diff) se

theorem istPrior_oleander_height (F : NettleForest) (mm : m∈F.nodes)
    (least : ∀p∈F.nodes,m≤p) (ep : e.Prime)
    (dvd : F.value∣2^e+1) (wide : e<2*F.width) :
    4*F.cost m+Nat.log 2 e≤e+14 :=
  istPrior_oleander_height_pow F mm least ep dvd wide (Nat.pow_log_le_self 2 ep.ne_zero)

#print axioms istPrior_oleander_odd
#print axioms istPrior_oleander_height_pow
#print axioms istPrior_oleander_height

end FiveSeedForest
end

section
-- peony/PeonyRoot.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem istPrior_peony_path (F : NettleForest)
    (path : ∀p∈F.nodes,(F.kids p).card≤1) (dm : d∈F.nodes) : d%8≠3 := by
  obtain ⟨v,x,eq,_,mem⟩ := nettle_step F path dm
  have xr : x%2=1 ∧ x%3=1 := by
    rcases mem with rfl|xm
    · decide
    exact ⟨nettle_odd F xm,F.residue x xm⟩
  have dr := F.residue d dm
  intro bad
  by_cases hi : 3≤v
  · have dv : 8∣2^v*x := dvd_mul_of_dvd_left (pow_dvd_pow 2 hi) _
    omega
  have le : v≤2 := by omega
  interval_cases v <;> norm_num at eq <;> omega

theorem istPrior_peony_residue (H : PeonyLower e d a h u q)
    (od : d%2=1) (ou : u%2=1)
    (val : q=3+2^u+2^((u+3)/2) ∨ q+2^((u+3)/2)=3+2^u) : d%8=3 := by
  have first := H.first
  by_cases one : u=1
  · rw [one] at val first
    norm_num at val first
    have oq : q%8=1 := by omega
    have even := dvd_pow_self 2 (by have := H.high;have := H.ha;omega : a≠0)
    have r : (2^a-d)%4=1 ∨ (2^a-d)%4=3 := by have := H.below;omega
    have sqr : (2^a-d)^2%4=1 := by
      rw [sq,Nat.mul_mod]
      rcases r with r|r <;> rw [r]
    have mq : d*q%8=d%8 := by rw [Nat.mul_mod,oq,mul_one,Nat.mod_mod]
    omega
  have dv : 8∣2^u := pow_dvd_pow 2 (by omega : 3≤u)
  have dt : 8∣2^((u+3)/2) := pow_dvd_pow 2 (by omega : 3≤(u+3)/2)
  have oq : q%8=3 := by omega
  have dd := dvd_mul_of_dvd_left dv ((2^a-d)^2)
  have mq : d*q%8=(d%8*3)%8 := by rw [Nat.mul_mod,oq]
  omega

theorem istPrior_peony_partner (H : PeonyLower e d a h u q) (ep : e.Prime)
    (odd : Odd e) (ne : ¬3∣d) (room : 4*2^u+q+4<e) :
    q=3+2^u+2^((u+3)/2) ∨ q+2^((u+3)/2)=3+2^u := by
  have ou : u%2=1 := by have := H.split;have := Nat.odd_iff.mp odd;omega
  have split : e=a+(a+u) := by have := H.split;omega
  have lt : a<a+u := by omega
  obtain ⟨f,df⟩ := H.dvd
  obtain ⟨fm,dm⟩ := istPrior_sorrel_pair ep odd (df.trans (mul_comm _ _)).symm ne
  obtain ⟨q',ex,_,id⟩ := yew_identity (df.trans (mul_comm _ _)).symm split lt
  rw [Nat.add_sub_cancel_left,show elmDistance d (2^a)=2^a-d by
    unfold elmDistance;have := H.below;omega,H.first] at id
  have qq := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt H.big) id
  have rel := fm.add (dm.mul_left (2^u))
  rw [Nat.add_sub_cancel_left,←qq] at ex
  rw [ex,mul_one] at rel
  have tail := (istPrior_oleander_limit ou).2
  have bp : 2≤2^u := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤u by omega)
  have y := istPrior_oleander_exact ep odd split lt (x:=3+2^u) (q:=q)
    (by rw [Nat.add_sub_cancel_left];omega) (by rw [Nat.add_sub_cancel_left];omega) rel
  rwa [Nat.add_sub_cancel_left] at y

#print axioms istPrior_peony_path
#print axioms istPrior_peony_residue
#print axioms istPrior_peony_partner

end FiveSeedForest
end

section
-- peony/PeonySingle.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem istPrior_peony_single (F : NettleForest) (path : ∀p∈F.nodes,(F.kids p).card≤1)
    (dm : d∈F.nodes) (H : PeonyLower e d a h u q)
    (ep : e.Prime) (odd : Odd e) : e≤4*2^u+q+4 := by
  by_contra! room
  have ou : u%2=1 := by have := H.split;have := Nat.odd_iff.mp odd;omega
  have ne : ¬3∣d := by have := F.residue d dm;omega
  exact istPrior_peony_path F path dm (istPrior_peony_residue H (nettle_odd F dm) ou
    (istPrior_peony_partner H ep odd ne room))

theorem istPrior_peony_power (H : PeonyLower e d a h u q) (bd : 2^s≤2^k*q) :
    s+2*h<a+u+6+k := by
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
  rw [pow_add]
  apply (Nat.mul_le_mul_right _ bd).trans_lt
  rw [mul_assoc,pow_add,mul_comm _ (2^k)]
  exact Nat.mul_lt_mul_of_pos_left H.limit (by positivity)

theorem istPrior_peony_band (H : PeonyLower e d a h u q)
    (partner : e≤4*2^u+q+4) (low : 2^u<2*q) (se : 2^s≤e) : 4*h+s≤e+15 := by
  have x := istPrior_peony_power H (k:=1) low.le
  have y := istPrior_peony_power H (s:=s) (k:=4) (by norm_num;omega)
  have := H.split
  omega

theorem istPrior_peony_exception (F : NettleForest) (mm : m∈F.nodes)
    (least : ∀p∈F.nodes,m≤p) (ep : e.Prime) (dvd : F.value∣2^e+1)
    (fail : e+15<4*F.cost m+Nat.log 2 e) :
    F.leaves={m} ∧ ∃u q,PeonyLower e F.value F.width (F.cost m) u q ∧
      2*q≤2^u ∧ e≤4*2^u+q+4 := by
  have se := Nat.pow_log_le_self 2 ep.ne_zero
  have narrow : 2*F.width≤e := by
    by_contra! wide
    have := istPrior_oleander_height F mm least ep dvd wide
    omega
  have single : ∀p∈F.leaves,p=m := by
    intro p pm
    by_contra ne
    have five := (peony_multiple F mm least dvd narrow pm ne).2
    have := nettle_log_multi (by omega : 13*F.cost m<3*e+40) se
    omega
  obtain ⟨u,split⟩ := Nat.exists_eq_add_of_le narrow
  obtain ⟨q,H⟩ := peony_lower F mm least dvd split
  obtain ⟨dm,path⟩ := nettle_path F mm single H.big
  have partner := istPrior_peony_single F path dm H ep (istPrior_oleander_odd F mm least ep dvd)
  refine ⟨?_,u,q,H,?_,partner⟩
  · ext p
    rw [mem_singleton]
    exact ⟨single p,fun eq => eq.symm ▸ nettle_least F mm least⟩
  by_contra! low
  exact fail.not_ge (istPrior_peony_band H partner low se)

#print axioms istPrior_peony_single
#print axioms istPrior_peony_power
#print axioms istPrior_peony_band
#print axioms istPrior_peony_exception

end FiveSeedForest
end

section
-- jade/JadeSign.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem istPrior_jade_sign (ep : e.Prime) (odd : Odd e) :
    ((e%8=1 ∨ e%8=7) ∧ 2^(e/2) ≡ 1 [MOD e]) ∨
    ((e%8=3 ∨ e%8=5) ∧ 2^(e/2)+1 ≡ 0 [MOD e]) := by
  let : Fact e.Prime := ⟨ep⟩
  have parity := Nat.odd_iff.mp odd
  have ne : e≠2 := by omega
  have two : (2:ZMod e)≠0 := by
    have h := ep.two_le
    have lo : ¬e∣2 := fun dv => by have := Nat.le_of_dvd (by decide : 0<2) dv;omega
    have : ((2:ℕ):ZMod e)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp lo
    simpa using this
  have iff := (ZMod.euler_criterion e two).symm.trans (ZMod.exists_sq_eq_two_iff ne)
  by_cases yes : e%8=1 ∨ e%8=7
  · refine Or.inl ⟨yes,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
    push_cast
    exact iff.mpr yes
  have neg := (ZMod.pow_div_two_eq_neg_one_or_one e two).resolve_left (mt iff.mp yes)
  refine Or.inr ⟨by omega,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  push_cast
  rw [neg,neg_add_cancel]

theorem istPrior_jade_partner (H : PeonyLower e d a h u q) (odd : Odd e)
    (dm : d ≡ 1 [MOD L]) (pow : 2^e ≡ 2 [MOD L]) :
    2^(e/2)*2^((u+3)/2)+q ≡ 3+2^u [MOD L] := by
  have id := (dm.symm.mul_left (2^(e/2)*2^((u+3)/2)+q))
  rw [mul_one,mul_comm _ d,jade_identity H odd] at id
  have right := (pow.add_left 1).add ((dm.pow 2).mul_left (2^u))
  rw [one_pow,mul_one] at right
  exact id.trans right

#print axioms istPrior_jade_sign
#print axioms istPrior_jade_partner

end FiveSeedForest
end

section
-- jade/JadePair.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem istPrior_jade_pos (H : PeonyLower e d a h u q) (odd : Odd e)
    (dm : d ≡ 1 [MOD L]) (sign : 2^(e/2) ≡ 1 [MOD L]) :
    2^((u+3)/2)+q ≡ 3+2^u [MOD L] := by
  have pow : 2^e ≡ 2 [MOD L] := by
    have := Nat.odd_iff.mp odd
    conv_lhs => rw [show e=e/2*2+1 by omega,pow_succ,pow_mul]
    simpa using (sign.pow 2).mul_right 2
  have link := ((sign.symm.mul_right (2^((u+3)/2))).add_right q).trans (istPrior_jade_partner H odd dm pow)
  rwa [one_mul] at link

theorem istPrior_jade_neg (H : PeonyLower e d a h u q) (odd : Odd e)
    (dm : d ≡ 1 [MOD L]) (sign : 2^(e/2)+1 ≡ 0 [MOD L]) :
    q ≡ 3+2^u+2^((u+3)/2) [MOD L] := by
  have pow : 2^e ≡ 2 [MOD L] := by
    have := Nat.odd_iff.mp odd
    conv_lhs => rw [show e=e/2*2+1 by omega,pow_succ,pow_mul]
    have sq : (2^(e/2))^2 ≡ 1 [MOD L] := by
      apply Nat.ModEq.add_right_cancel' (2^(e/2))
      have prod := sign.mul_right (2^(e/2))
      rw [zero_mul] at prod
      have aux := prod.trans sign.symm
      rwa [add_mul,one_mul,←sq,add_comm (2^(e/2)) 1] at aux
    simpa using sq.mul_right 2
  have rel := (istPrior_jade_partner H odd dm pow).add_right (2^((u+3)/2))
  have aux := (sign.mul_right (2^((u+3)/2))).add_right q
  rw [add_mul,one_mul,zero_mul,zero_add,add_right_comm] at aux
  exact aux.symm.trans rel

#print axioms istPrior_jade_pos
#print axioms istPrior_jade_neg

end FiveSeedForest
end

section
-- jade/JadeSmall.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem istPrior_jade_five (res : e%8=5) : 2^(e/2)+1 ≡ 0 [MOD 5] := by
  rw [show e/2=4*(e/8)+2 by omega,pow_add,pow_mul]
  have md := (show (2:ℕ)^4 ≡ 1 [MOD 5] by decide).pow (e/8)
  rw [one_pow] at md
  exact ((md.mul_right (2^2)).add_right 1).trans (by decide)

theorem istPrior_jade_three (res : e%4=3) : 2^(e/2)+1 ≡ 0 [MOD 3] := by
  rw [show e/2=2*(e/4)+1 by omega,pow_add,pow_mul]
  have md := (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow (e/4)
  rw [one_pow] at md
  exact ((md.mul_right (2^1)).add_right 1).trans (by decide)

theorem istPrior_jade_eight (odd : Odd e) (md : e*k%8=2) :
    (e%4=1 → k%8=2) ∧ (e%4=3 → k%8=6) := by
  have := Nat.odd_iff.mp odd
  rw [Nat.mul_mod] at md
  rcases (show e%8=1 ∨ e%8=3 ∨ e%8=5 ∨ e%8=7 by omega) with h|h|h|h <;>
    rw [h] at md <;> omega

theorem istPrior_jade_cancel (ep : e.Prime) (lt : L<e) (lp : 0<L) (dv : L∣e*k) : L∣k := by
  have cop := ep.coprime_iff_not_dvd.mpr (show ¬e∣L from fun d => lt.not_ge (Nat.le_of_dvd lp d))
  exact cop.symm.dvd_of_dvd_mul_left dv

#print axioms istPrior_jade_five
#print axioms istPrior_jade_three
#print axioms istPrior_jade_eight
#print axioms istPrior_jade_cancel

end FiveSeedForest
end

section
-- jade/JadeScale.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem istPrior_jade_scale (large : 65536≤e) (cap : 2*q≤2^u) (old : e≤4*2^u+q+4) :
    13≤u ∧ 32*2^((u+3)/2)≤2^u ∧ 8∣2^u ∧ 8∣2^((u+3)/2) ∧ 3<2^((u+3)/2) := by
  have low : 13≤u := by
    by_contra! small
    have := Nat.pow_le_pow_right (by decide : 0<2) (show u≤12 by omega)
    omega
  have mid : 3≤(u+3)/2 := by omega
  refine ⟨low,?_,pow_dvd_pow 2 (by omega : 3≤u),pow_dvd_pow 2 mid,?_⟩
  · rw [show (32:ℕ)=2^5 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact lt_of_lt_of_le (by decide : (3:ℕ)<2^3) (Nat.pow_le_pow_right (by decide) mid)

theorem istPrior_jade_lift (H : PeonyLower e d j h u q)
    (gap : 9≤e+4-4*h) : 2*2^((u+3)/2)<q := by
  have split := H.split
  have hj := H.ha
  have hi := H.below
  have pos : 0<2^((u+3)/2) := by positivity
  have scale : 2^j*(2*2^((u+3)/2))≤2^u*(2^(j-h))^2 := by
    rw [←pow_succ',←pow_add,←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have cap := scale.trans (Nat.mul_le_mul_left (2^u) (Nat.pow_le_pow_left H.low 2))
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le d)
  exact (Nat.mul_lt_mul_of_pos_right hi (by positivity : 0<2*2^((u+3)/2))).trans_le
    (cap.trans (by rw [←H.first];omega))

#print axioms istPrior_jade_scale
#print axioms istPrior_jade_lift

end FiveSeedForest
end

section
-- jade/JadePlus.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem istPrior_jade_plus (H : PeonyLower e d j h u q) (ep : e.Prime) (odd : Odd e)
    (large : 65536≤e) (cap : 2*q≤2^u) (old : e≤4*2^u+q+4)
    (dv : 120*e∣d-1) (choice : e%8=1 ∨ e%8=7) (sign : 2^(e/2) ≡ 1 [MOD e]) :
    ∃k, 2^((u+3)/2)+q+e*k=3+2^u ∧ e*k<2^u ∧
       ((e%8=1 ∧ k%120=90) ∨ (e%8=7 ∧ k%8=6 ∧ ¬3∣k)) := by
  obtain ⟨lo,bound,eight,veight,big⟩ := istPrior_jade_scale large cap old
  obtain ⟨dm,dm15,d8⟩ := jade_small_mod dv (by have := H.big;omega)
  have q8 := fern_eight d8 H.first (by omega)
  have mod := istPrior_jade_pos H odd dm sign
  obtain ⟨k,_,eq⟩ := hlsPrior_jade_difference (by omega) mod
  have k8 := istPrior_jade_eight (k:=k) odd (by omega)
  refine ⟨k,eq,by omega,?_⟩
  rcases choice with res|res
  · have aux := istPrior_jade_pos H odd dm15 (hlsPrior_jade_one res)
    unfold Nat.ModEq at aux
    have div := istPrior_jade_cancel (k:=k) ep (by omega : 15<e) (by decide) (by omega)
    exact Or.inl ⟨res,by omega⟩
  have aux := istPrior_jade_neg H odd (dm15.of_dvd (by decide : 3∣15)) (istPrior_jade_three (by omega))
  unfold Nat.ModEq at aux
  have non : ¬3∣2^((u+3)/2) := fun h => by have := Nat.prime_three.dvd_of_dvd_pow h;omega
  refine Or.inr ⟨res,by omega,?_⟩
  intro h
  have := dvd_mul_of_dvd_right h e
  omega

#print axioms istPrior_jade_plus

end FiveSeedForest
end

section
-- jade/JadeMinus.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem istPrior_jade_minus (H : PeonyLower e d j h u q) (ep : e.Prime) (odd : Odd e)
    (large : 65536≤e) (cap : 2*q≤2^u) (old : e≤4*2^u+q+4)
    (dv : 120*e∣d-1) (choice : e%8=3 ∨ e%8=5) (sign : 2^(e/2)+1 ≡ 0 [MOD e]) :
    ∃k, q+e*k=3+2^u+2^((u+3)/2) ∧ 16*(e*k)≤17*2^u ∧
      (9≤e+4-4*h → e*k<2^u) ∧
      ((e%8=3 ∧ k%24=6) ∨ (e%8=5 ∧ k%40=10)) := by
  obtain ⟨lo,bound,eight,veight,big⟩ := istPrior_jade_scale large cap old
  obtain ⟨dm,dm15,d8⟩ := jade_small_mod dv (by have := H.big;omega)
  have q8 := fern_eight d8 H.first (by omega)
  have mod := istPrior_jade_neg H odd dm sign
  obtain ⟨k,_,eq⟩ := hlsPrior_jade_difference (by omega) mod
  have k8 := istPrior_jade_eight (k:=k) odd (by omega)
  refine ⟨k,eq,by omega,fun gap => by have := istPrior_jade_lift H gap;omega,?_⟩
  rcases choice with res|res
  · have aux := istPrior_jade_neg H odd (dm15.of_dvd (by decide : 3∣15)) (istPrior_jade_three (by omega))
    unfold Nat.ModEq at aux
    have div := istPrior_jade_cancel (k:=k) ep (by omega : 3<e) (by decide) (by omega)
    exact Or.inl ⟨res,by omega⟩
  have aux := istPrior_jade_neg H odd (dm15.of_dvd (by decide : 5∣15)) (istPrior_jade_five res)
  unfold Nat.ModEq at aux
  have div := istPrior_jade_cancel (k:=k) ep (by omega : 5<e) (by decide) (by omega)
  exact Or.inr ⟨res,by omega⟩

#print axioms istPrior_jade_minus

end FiveSeedForest
end

section
-- jade/JadeBound.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem istPrior_jade_bound (H : PeonyLower e d j h u q) (ep : e.Prime) (odd : Odd e)
    (large : 65536≤e) (cap : 2*q≤2^u) (old : e≤4*2^u+q+4)
    (dv : 120*e∣d-1) (oh : Odd h) (gp : 3≤e+4-4*h) (res : (e+4-4*h)%3≠2) :
    96*e≤17*2^u ∧ (e+1≠4*h → 6*e<2^u) ∧
    (e%8=1 → 90*e<2^u) ∧ (e%8=5 → 10*e<2^u) ∧ (e%8=7 → 14*e<2^u) := by
  have ho := Nat.odd_iff.mp oh
  rcases istPrior_jade_sign ep odd with ⟨c,s⟩|⟨c,s⟩
  · obtain ⟨k,_,bound,hk⟩ := istPrior_jade_plus H ep odd large cap old dv c s
    rcases hk with ⟨r,m⟩|⟨r,m,p⟩
    · have := Nat.mul_le_mul_left e (show 90≤k by omega)
      omega
    have := Nat.mul_le_mul_left e (show 14≤k by omega)
    omega
  obtain ⟨k,_,bound,gain,hk⟩ := istPrior_jade_minus H ep odd large cap old dv c s
  rcases hk with ⟨r,m⟩|⟨r,m⟩
  · have := Nat.mul_le_mul_left e (show 6≤k by omega)
    omega
  have := Nat.mul_le_mul_left e (show 10≤k by omega)
  omega

theorem istPrior_jade_log (pos : 0<e) (bound : 2^k*e<2^u) :
    Nat.log 2 e+k+1≤u := by
  have le := Nat.mul_le_mul_left (2^k) (Nat.pow_log_le_self 2 pos.ne')
  rw [←pow_add,add_comm k] at le
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (le.trans_lt bound)

#print axioms istPrior_jade_bound
#print axioms istPrior_jade_log

end FiveSeedForest
end

section
-- jade/JadePrime.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem istPrior_jade_prime {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let u := e-2*j
    4*h+Nat.log 2 e≤e+15 ∨
      (2*j<e ∧ 96*e≤17*2^u ∧ (e+1≠4*h → 6*e<2^u) ∧
       (e%8=1 → 90*e<2^u) ∧ (e%8=5 → 10*e<2^u) ∧ (e%8=7 → 14*e<2^u)) := by
  intro e j h u
  by_cases ok : 4*h+Nat.log 2 e≤e+15
  · exact Or.inl ok
  obtain ⟨_,_,dv⟩ := (camellia_residue D free).resolve_left ok
  obtain ⟨large,_,_,_,low,_,res,_⟩ := (gardenia_data D free).resolve_left ok
  obtain ⟨F,m,_,val,_,mm,least,_,w,ht,_⟩ := camellia_decode D free
  have dvd : F.value∣2^e+1 := by rw [val];exact free.2.1
  have bad : e+15<4*F.cost m+Nat.log 2 e := by rw [←ht];exact Nat.lt_of_not_ge ok
  obtain ⟨_,r,q,H,cap,old⟩ := istPrior_peony_exception F mm least ep dvd bad
  rw [val,←w,←ht] at H
  have split : e=2*j+r := H.split
  have odd : Odd e := ep.odd_of_ne_two (by have : 65536≤e := large;change e≠2;omega)
  have := Nat.odd_iff.mp odd
  have eq : u=r := by unfold u;omega
  rw [eq]
  exact Or.inr ⟨by omega,istPrior_jade_bound H ep odd large cap old dv (camellia_leaf D free).2.2 low res⟩

theorem istPrior_jade_range {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let s := Nat.log 2 e
    (e≤2*j+s+2 ∨ (e%8≠3 ∧ e≤2*j+s+3) ∨ (e%8=1 ∧ e≤2*j+s+6)) →
      4*h+s≤e+15 := by
  intro e j h s hit
  by_contra bad
  obtain ⟨side,main,_,one,five,seven⟩ := (istPrior_jade_prime D free ep).resolve_left bad
  have pos : 0<e := ep.pos
  have odd : Odd e := ep.odd_of_ne_two (by have := ((iris_candidate D free).resolve_left bad).1;omega)
  have := Nat.odd_iff.mp odd
  have base := istPrior_jade_log (u:=padicValNat 2 n-2*bayWidth d) (k:=2) pos (by omega)
  by_cases c : e%8=1
  · have b := one c
    have := istPrior_jade_log (u:=padicValNat 2 n-2*bayWidth d) (k:=6) pos (by omega)
    omega
  have hi : e%8=5 ∨ e%8=7 := by omega
  have := istPrior_jade_log (u:=padicValNat 2 n-2*bayWidth d) (k:=3) pos (by
    rcases hi with r|r
    · have := five r;omega
    have := seven r;omega)
  omega

#print axioms istPrior_jade_prime
#print axioms istPrior_jade_range

end FiveSeedForest
end

section
-- xenon/XenonCRT.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def istPrior_xenonSign (e : ℕ) : ℕ := if e%8=1 ∨ e%8=7 then 14 else 1

def istPrior_xenonTerm (e u : ℕ) : ℕ :=
  2+14*2^(e%4)+(2^(e%8/2)+istPrior_xenonSign e)*2^((u%8+3)/2)

def istPrior_xenonK (e u : ℕ) : ℕ :=
  ((e%120)^3*(90+16*istPrior_xenonTerm e u))%120

theorem istPrior_xenon_four (res : e%6=1) (five : ¬5∣e) : e^4 ≡ 1 [MOD 120] := by
  have tab : ∀ r : Fin 120, r.val%6=1 → r.val%5≠0 → r.val^4%120=1 := by decide +kernel
  have base : e ≡ e%120 [MOD 120] := by unfold Nat.ModEq;rw [Nat.mod_mod]
  exact (base.pow 4).trans (tab ⟨e%120,Nat.mod_lt _ (by decide)⟩ (by dsimp;omega)
    (by dsimp;omega))

theorem istPrior_xenon_crt (res : e%6=1) (five : ¬5∣e) (eight : e*k%8=2)
    (small : e*k ≡ istPrior_xenonTerm e u [MOD 15]) : k%120=istPrior_xenonK e u := by
  have md : e*k ≡ 90+16*istPrior_xenonTerm e u [MOD 120] := by
    unfold Nat.ModEq at *
    omega
  have base : e ≡ e%120 [MOD 120] := by unfold Nat.ModEq;rw [Nat.mod_mod]
  have lhs := (istPrior_xenon_four res five).symm.mul_right k
  rw [one_mul,pow_succ, mul_assoc] at lhs
  exact lhs.trans ((base.pow 3).mul md)

theorem istPrior_xenon_period (eq : a%4=b%4) : 2^a ≡ 2^b [MOD 15] := by
  have reduce (x : ℕ) : 2^x ≡ 2^(x%4) [MOD 15] := by
    have aux := ((show 2^4 ≡ 1 [MOD 15] by decide).pow (x/4)).mul_left (2^(x%4))
    rw [one_pow,mul_one,←pow_mul,←pow_add,Nat.mod_add_div] at aux
    exact aux
  exact (reduce a).trans (by rw [eq];exact (reduce b).symm)

#print axioms istPrior_xenon_four
#print axioms istPrior_xenon_crt
#print axioms istPrior_xenon_period

end FiveSeedForest
end

section
-- xenon/XenonFifteen.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem istPrior_xenon_term (e u : ℕ) :
    2+14*2^e+(2^(e/2)+istPrior_xenonSign e)*2^((u+3)/2) ≡ istPrior_xenonTerm e u [MOD 15] := by
  have a := istPrior_xenon_period (a:=e) (b:=e%4) (by omega)
  have b := istPrior_xenon_period (a:=e/2) (b:=e%8/2) (by omega)
  have c := istPrior_xenon_period (a:=(u+3)/2) (b:=(u%8+3)/2) (by omega)
  exact ((a.mul_left 14).add_left 2).add ((b.add_right (istPrior_xenonSign e)).mul c)

def istPrior_XenonEq (e u q k : ℕ) : Prop :=
  ((e%8=1 ∨ e%8=7) ∧ 2^((u+3)/2)+q+e*k=3+2^u) ∨
  ((e%8=3 ∨ e%8=5) ∧ q+e*k=3+2^u+2^((u+3)/2))

theorem istPrior_xenon_fifteen (H : PeonyLower e d j h u q) (odd : Odd e)
    (dm : d ≡ 1 [MOD 15]) (eq : istPrior_XenonEq e u q k) :
    e*k ≡ istPrior_xenonTerm e u [MOD 15] := by
  have aux := kalmia_partner (show KalmiaSide e d j h u q 1 from Or.inl ⟨rfl,H⟩) odd dm
  rw [mul_one] at aux
  apply Nat.ModEq.trans _ (istPrior_xenon_term e u)
  unfold Nat.ModEq at aux ⊢
  rw [add_mul (2^(e/2))]
  unfold istPrior_xenonSign
  rcases eq with ⟨c,eq⟩|⟨c,eq⟩
  · rw [if_pos c]
    omega
  rw [if_neg (by omega),one_mul]
  omega

#print axioms istPrior_xenon_term
#print axioms istPrior_xenon_fifteen

end FiveSeedForest
end

section
-- xenon/XenonSign.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem istPrior_xenon_sign (H : PeonyLower e d j h u q) (ep : e.Prime) (odd : Odd e)
    (large : 65536≤e) (cap : 2*q≤2^u) (old : e≤4*2^u+q+4)
    (dv : 120*e∣d-1) (oh : Odd h) (gp : 3≤e+4-4*h) (res : (e+4-4*h)%3≠2) :
    ∃ k, istPrior_XenonEq e u q k ∧ 16*(e*k)≤17*2^u ∧ (e+1≠4*h → e*k<2^u) := by
  have ho := Nat.odd_iff.mp oh
  rcases istPrior_jade_sign ep odd with ⟨c,s⟩|⟨c,s⟩
  · obtain ⟨k,eq,bound,_⟩ := istPrior_jade_plus H ep odd large cap old dv c s
    exact ⟨k,Or.inl ⟨c,eq⟩,by omega,fun _ => bound⟩
  obtain ⟨k,eq,bound,gain,_⟩ := istPrior_jade_minus H ep odd large cap old dv c s
  exact ⟨k,Or.inr ⟨c,eq⟩,bound,fun ne => gain (by omega)⟩

theorem istPrior_xenon_exact (H : PeonyLower e d j h u q) (ep : e.Prime) (r : e%6=1)
    (large : 65536≤e) (cap : 2*q≤2^u) (old : e≤4*2^u+q+4)
    (dv : 120*e∣d-1) (eq : istPrior_XenonEq e u q k) : k%120=istPrior_xenonK e u := by
  obtain ⟨lo,_,eight,veight,_⟩ := istPrior_jade_scale large cap old
  obtain ⟨_,dm15,d8⟩ := jade_small_mod dv (by have := H.big;omega)
  have q8 := fern_eight d8 H.first (by omega)
  have five : ¬5∣e := by
    intro hit
    have := (Nat.dvd_prime ep).mp hit
    omega
  refine istPrior_xenon_crt r five ?_ (istPrior_xenon_fifteen H (Nat.odd_iff.mpr (by omega)) dm15 eq)
  rcases eq with ⟨_,eq⟩|⟨_,eq⟩ <;> omega

#print axioms istPrior_xenon_sign
#print axioms istPrior_xenon_exact

end FiveSeedForest
end

section
-- xenon/XenonWitness.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

structure istPrior_XenonWitness (e d j h u q k : ℕ) : Prop where
  lower : PeonyLower e d j h u q
  path : WattlePath d
  dv : 120*e∣d-1
  far : 13≤u
  eq : istPrior_XenonEq e u q k
  exactK : k%120=istPrior_xenonK e u
  bound : 16*(e*k)≤17*2^u
  gain : e+1≠4*h → e*k<2^u

theorem istPrior_xenon_witness {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let u := e-2*j
    4*h+Nat.log 2 e≤e+15 ∨
      (2*j<e ∧ ∃ q k, istPrior_XenonWitness e d j h u q k) := by
  intro e j h u
  by_cases ok : 4*h+Nat.log 2 e≤e+15
  · exact Or.inl ok
  obtain ⟨_,path,dv⟩ := (camellia_residue D free).resolve_left ok
  obtain ⟨large,_,_,_,low,_,res,_⟩ := (gardenia_data D free).resolve_left ok
  obtain ⟨F,m,_,val,_,mm,least,_,w,ht,_⟩ := camellia_decode D free
  have dvd : F.value∣2^e+1 := by rw [val];exact free.2.1
  have bad : e+15<4*F.cost m+Nat.log 2 e := by rw [←ht];exact Nat.lt_of_not_ge ok
  obtain ⟨_,r,q,H,cap,old⟩ := istPrior_peony_exception F mm least ep dvd bad
  rw [val,←w,←ht] at H
  have split : e=2*j+r := H.split
  have mod : e%6=1 := D.residue
  have odd : Odd e := Nat.odd_iff.mpr (by omega)
  have eq : u=r := by unfold u;omega
  rw [eq]
  obtain ⟨k,sg,bound,gain⟩ := istPrior_xenon_sign H ep odd large cap old dv (camellia_leaf D free).2.2 low res
  have key := istPrior_xenon_exact H ep mod large cap old dv sg
  have far := (istPrior_jade_scale large cap old).1
  exact Or.inr ⟨by omega,q,k,H,path,dv,far,sg,key,bound,gain⟩

#print axioms istPrior_xenon_witness

end FiveSeedForest
end

section
-- xenon/XenonPrime.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem istPrior_xenon_limit (W : istPrior_XenonWitness e d j h u q k) (pos : 0<e)
    (short : u≤Nat.log 2 e+a) : 16*k≤17*2^a := by
  have le : 2^u≤e*2^a := (Nat.pow_le_pow_right (by decide : 0<2) short).trans (by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 pos.ne'))
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [mul_left_comm e 16,mul_left_comm e 17]
  exact W.bound.trans (Nat.mul_le_mul_left _ le)

theorem istPrior_xenon_unique (W : istPrior_XenonWitness e d j h u q k) (pos : 0<e)
    (short : u≤Nat.log 2 e+6) : k=istPrior_xenonK e u ∧ k≤68 := by
  have cap := istPrior_xenon_limit W pos short
  exact ⟨(Nat.mod_eq_of_lt (by omega : k<120)).symm.trans W.exactK,by omega⟩

#print axioms istPrior_xenon_limit
#print axioms istPrior_xenon_unique

end FiveSeedForest
end

section
-- xenon/XenonTable.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem istPrior_xenon_reduce (e u : ℕ) : istPrior_xenonK (e%120) (u%8)=istPrior_xenonK e u := by
  unfold istPrior_xenonK istPrior_xenonTerm istPrior_xenonSign
  rw [Nat.mod_mod,Nat.mod_mod,show e%120%8=e%8 by omega,show e%120%4=e%4 by omega]

theorem istPrior_xenon_table (res : e%6=1) (five : e%5≠0) (ou : u%2=1) :
    let k := istPrior_xenonK e u
    (e%8=1 → k=90) ∧
    (e%8=3 → (k=6 ∧ ((u%8=1 ∧ e%120=91) ∨ (u%8=3 ∧ e%120=43) ∨
      (u%8=5 ∧ e%120=67))) ∨ 30≤k) ∧
    (e%8=5 → (k=10 ∧ u%4=3) ∨ k=50) ∧
    (e%8=7 → (k=14 ∧ u%8=7 ∧ e%120=7) ∨
      (k=22 ∧ ((u%8=1 ∧ e%120=31) ∨ (u%8=5 ∧ e%120=103))) ∨ 38≤k) := by
  have test : ∀ i : Fin 120, i.val%6=1 → i.val%5≠0 → ∀ j : Fin 8, j.val%2=1 →
      let e := i.val
      let u := j.val
      let k := istPrior_xenonK e u
      (e%8=1 → k=90) ∧
    (e%8=3 → (k=6 ∧ ((u%8=1 ∧ e%120=91) ∨ (u%8=3 ∧ e%120=43) ∨
      (u%8=5 ∧ e%120=67))) ∨ 30≤k) ∧
    (e%8=5 → (k=10 ∧ u%4=3) ∨ k=50) ∧
    (e%8=7 → (k=14 ∧ u%8=7 ∧ e%120=7) ∨
      (k=22 ∧ ((u%8=1 ∧ e%120=31) ∨ (u%8=5 ∧ e%120=103))) ∨ 38≤k) := by decide +kernel
  have aux := test ⟨e%120,Nat.mod_lt _ (by decide)⟩ (by dsimp;omega) (by dsimp;omega)
    ⟨u%8,Nat.mod_lt _ (by decide)⟩ (by dsimp;omega)
  dsimp only at aux
  rw [istPrior_xenon_reduce,show e%120%8=e%8 by omega,show u%8%4=u%4 by omega,
    Nat.mod_mod,Nat.mod_mod] at aux
  exact aux

#print axioms istPrior_xenon_reduce
#print axioms istPrior_xenon_table

end FiveSeedForest
end

section
-- xenon/XenonRange.lean
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem istPrior_xenon_small (W : istPrior_XenonWitness e d j h u q k) (ep : e.Prime) (res : e%6=1)
    (short : u≤Nat.log 2 e+4) :
    (k=6 ∧ ((u%8=1 ∧ e%120=91) ∨ (u%8=3 ∧ e%120=43) ∨ (u%8=5 ∧ e%120=67))) ∨
    (k=10 ∧ e%8=5 ∧ u%4=3) ∨ (k=14 ∧ e%120=7 ∧ u%8=7) := by
  have ou : u%2=1 := by have := W.lower.split;omega
  have five : e%5≠0 := by
    intro bad
    have := (Nat.dvd_prime ep).mp (Nat.dvd_of_mod_eq_zero bad : 5∣e)
    omega
  have tab := istPrior_xenon_table res five ou
  dsimp only at tab
  have eq := (istPrior_xenon_unique W ep.pos (by omega)).1
  rw [←eq] at tab
  have cap := istPrior_xenon_limit W ep.pos short
  obtain ⟨one,three,five',seven⟩ := tab
  rcases (show e%8=1 ∨ e%8=3 ∨ e%8=5 ∨ e%8=7 by omega) with r|r|r|r
  · have := one r;omega
  · exact Or.inl ((three r).resolve_right (by omega))
  · obtain ⟨a,b⟩ := (five' r).resolve_right (by omega)
    exact Or.inr (Or.inl ⟨a,r,b⟩)
  obtain ⟨a,b,c⟩ := (seven r).resolve_right (by omega)
  exact Or.inr (Or.inr ⟨a,c,b⟩)

theorem istPrior_xenon_range {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let u := e-2*j
    u≤Nat.log 2 e+4 → 4*h+Nat.log 2 e≤e+15 ∨
      (2*j<e ∧ ((u%8=1 ∧ e%120=91) ∨ (u%8=3 ∧ e%120=43) ∨ (u%8=5 ∧ e%120=67) ∨
       (e%8=5 ∧ u%4=3) ∨ (e%120=7 ∧ u%8=7))) := by
  intro e j h u short
  rcases istPrior_xenon_witness D free ep with ok|⟨side,q,k,W⟩
  · exact Or.inl ok
  have tab := istPrior_xenon_small W ep D.residue short
  exact Or.inr ⟨side,by tauto⟩

#print axioms istPrior_xenon_small
#print axioms istPrior_xenon_range

end FiveSeedForest
end
