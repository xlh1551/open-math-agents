import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}


def elmDistance (a b : ℕ) := (a-b)+(b-a)

theorem yew_square (p q : ℕ) :
    elmDistance p q^2+2*p*q=p^2+q^2 := by
  unfold elmDistance
  rcases le_total p q with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add]
    have eq : q-p+p=q := by omega
    nlinarith [congrArg (fun z => z^2) eq]
  rw [Nat.sub_eq_zero_of_le h,add_zero]
  have eq : p-q+q=p := by omega
  nlinarith [congrArg (fun z => z^2) eq]

theorem yew_identity (df : d*f=2^e+1) (split : e=a+c) (lt : a<c) :
    ∃q : ℕ, d+2^(c-a)*f=2*2^c+q ∧
      elmDistance d (2^c)^2+2^(c-a)=d*q ∧
      2^(c-a)*elmDistance f (2^a)^2+1=f*q := by
  have step : 2^(c-a)*2^a=2^c := by rw [←pow_add,Nat.sub_add_cancel lt.le]
  rw [split,pow_add] at df
  have prod : 2^(c-a)*(d*f)=(2^c)^2+2^(c-a) := by
    rw [df,mul_add,←mul_assoc,step,mul_one,sq]
  have one := yew_square d (2^c)
  have two := yew_square f (2^a)
  have h : 2*2^c≤d+2^(c-a)*f := by
    have dp : 0<d := by
      by_contra! no
      rw [show d=0 by omega,zero_mul] at df
      omega
    apply Nat.le_of_mul_le_mul_left _ dp
    nlinarith only [one,prod, Nat.zero_le (elmDistance d (2^c)^2),Nat.zero_le (2^(c-a))]
  obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le h
  refine ⟨q,hq,?_,?_⟩
  · nlinarith only [one,prod,congrArg (fun z => d*z) hq]
  have e1 := congrArg (fun z => 2^(c-a)*z) two
  have e2 := congrArg (fun z => z*2^a) step
  have e3 := congrArg (fun z => z*f) step
  nlinarith only [e1,e2,e3,df,congrArg (fun z => f*z) hq]

theorem yew_grid (large : 1<q) (m1 : m≤a) (m2 : m≤u)
    (eq : 2^u*elmDistance f (2^a)^2+1=f*q) :
    2^m≤2*q*elmDistance f (2^a) := by
  have dv : 2^m∣2^u*elmDistance f (2^a)^2 := dvd_mul_of_dvd_left (pow_dvd_pow 2 m2) _
  have dv' : 2^m∣2^a*q := dvd_mul_of_dvd_left (pow_dvd_pow 2 m1) _
  let E := elmDistance f (2^a)
  have cmp : 2^m≤q*E+1 ∧ 1≤q*E := by
    rcases le_or_gt f (2^a) with le|gt
    · have pos : 0<E := by
        by_contra! no
        change 2^u*E^2+1=f*q at eq
        rw [show E=0 by omega,zero_pow (by decide : 2≠0),mul_zero,zero_add] at eq
        have fp : 0<f := Nat.pos_of_mul_pos_right (by omega : 0<f*q)
        have := Nat.le_mul_of_pos_left q fp
        omega
      have both := Nat.dvd_sub dv' dv
      have h : 2^a*q-2^u*elmDistance f (2^a)^2=q*E+1 := by
        have same : f+E=2^a := by unfold E elmDistance;omega
        have mass := congrArg (fun z => z*q) same
        rw [add_mul,mul_comm E] at mass
        omega
      rw [h] at both
      exact ⟨Nat.le_of_dvd (by omega) both,Nat.mul_pos (by omega) pos⟩
    have pos : 0<E := by unfold E elmDistance;omega
    have big : 1<q*E := large.trans_le (Nat.le_mul_of_pos_right _ pos)
    have both := Nat.dvd_sub dv dv'
    have h : 2^u*elmDistance f (2^a)^2-2^a*q=q*E-1 := by
      have same : 2^a+E=f := by unfold E elmDistance;omega
      have mass := congrArg (fun z => z*q) same
      rw [add_mul,mul_comm E] at mass
      omega
    rw [h] at both
    have := Nat.le_of_dvd (by omega : 0<q*E-1) both
    omega
  change 2^m≤2*q*E
  rw [mul_assoc]
  omega

theorem yew_power (large : 1<q) (m1 : m≤a) (m2 : m≤u)
    (eq : 2^u*elmDistance f (2^a)^2+1=f*q) :
    2^(u+2*m)<8*q^3*2^a := by
  let E := elmDistance f (2^a)
  have grid : 2^m≤2*q*E := yew_grid large m1 m2 eq
  have main : 2^u*E^2<f*q := eq.le
  rw [pow_add,mul_comm 2 m,pow_mul]
  by_cases low : f≤2*2^a
  · calc
      _ ≤ 2^u*(2*q*E)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left grid _)
      _ = 4*q^2*(2^u*E^2) := by ring
      _ < 4*q^2*(f*q) := Nat.mul_lt_mul_of_pos_left main (by
        have : 0<q := by omega
        positivity)
      _ ≤ 4*q^2*(2*2^a*q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ low)
      _ = _ := by ring
  have big : 2^a<E := by unfold E elmDistance;omega
  have high : f≤2*E := by unfold E elmDistance;omega
  have cut : 2^u*2^a<2*q := by
    refine Nat.lt_of_mul_lt_mul_right (show 2^u*2^a*E<2*q*E from ?_)
    calc
      _ ≤ 2^u*E^2 := by rw [mul_assoc,sq];exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right E big.le)
      _ < f*q := main
      _ ≤ 2*E*q := Nat.mul_le_mul_right _ high
      _ = _ := by ring
  have le : 2*q≤8*q^3 := by
    have h := Nat.pow_le_pow_right (by omega : 0<q) (show 1≤3 by decide)
    rw [pow_one] at h
    omega
  calc
    _ ≤ 2^u*(2^a)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.pow_le_pow_right (by decide : 0<2) m1) _)
    _ = 2^u*2^a*2^a := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (cut.trans_le le) (by positivity)

def alderCatalan : ℕ → ℕ
  | 0 => 1
  | n+1 => ∑i∈range (n+1), if _h : i≤n then alderCatalan i*alderCatalan (n-i) else 0
termination_by n => n
decreasing_by all_goals omega

theorem alder_recur (n : ℕ) :
    alderCatalan (n+1)=∑i∈range (n+1),alderCatalan i*alderCatalan (n-i) := by
  rw [alderCatalan]
  apply sum_congr rfl
  intro i hi
  exact dif_pos (Nat.le_of_lt_succ (mem_range.mp hi))

theorem alder_pos (n : ℕ) : 0<alderCatalan n := by
  induction n with
  | zero => rw [alderCatalan];decide
  | succ n ih =>
    rw [alder_recur]
    have le := single_le_sum (f:=fun i => alderCatalan i*alderCatalan (n-i))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.succ_pos n))
    rw [alderCatalan,one_mul,Nat.sub_zero] at le
    exact ih.trans_le le

def alderTerm (A B t i : ℕ) := alderCatalan i*A^(t-1-i)*B^i

def alderPoly (A B t : ℕ) := ∑i∈range t,alderTerm A B t i

theorem alder_step (A B t : ℕ) :
    alderPoly A B (t+1)=A*alderPoly A B t+alderCatalan t*B^t := by
  unfold alderPoly
  rw [sum_range_succ,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    unfold alderTerm
    rw [show t+1-1-i=t-1-i+1 by omega,pow_succ]
    ring
  simp only [alderTerm,Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one]

theorem alder_one (A B : ℕ) : alderPoly A B 1=1 := by
  rw [alder_step A B 0,alderCatalan]
  simp [alderPoly]

def alderPair (A B t : ℕ) (z : ℕ × ℕ) :=
  B*(alderTerm A B t z.1*alderTerm A B t z.2)

theorem alder_product (A B t : ℕ) :
    (∑z∈range t ×ˢ range t,alderPair A B t z)=B*alderPoly A B t^2 := by
  rw [sum_product,sq,alderPoly,sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,mul_sum]
  rfl

theorem alder_fiber (lt : k<t) :
    (∑z∈range t ×ˢ range t with z.1+z.2=k,alderPair A B t z) =
    A^(t-1)*alderTerm A B (t+1) (k+1) := by
  have mass (i : ℕ) (hi : i∈range (k+1)) :
      alderPair A B t (i,k-i) =
        A^(t-1)*(alderCatalan i*alderCatalan (k-i)*A^(t+1-1-(k+1))*B^(k+1)) := by
    have := mem_range.mp hi
    have pa : A^(t-1-i)*A^(t-1-(k-i))=A^(t-1)*A^(t+1-1-(k+1)) := by
      rw [←pow_add,←pow_add];congr 1;omega
    have pb : B*(B^i*B^(k-i))=B^(k+1) := by rw [←pow_add,Nat.add_sub_of_le (by omega),pow_succ']
    simp only [alderPair,alderTerm]
    calc
      _ = (alderCatalan i*alderCatalan (k-i)) *
          (A^(t-1-i)*A^(t-1-(k-i))) * (B*(B^i*B^(k-i))) := by ring
      _ = _ := by rw [pa,pb];ring
  rw [alderTerm,alder_recur,sum_mul,sum_mul,mul_sum]
  symm
  refine sum_bij' (fun i _ => (i,k-i)) (fun z _ => z.1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_range,mem_filter,mem_product] at *
    omega
  · intro z hz
    simp only [mem_range,mem_filter,mem_product] at *
    omega
  · exact fun _ _ => rfl
  · rintro ⟨i,j⟩ hz
    have h : i+j=k := (mem_filter.mp hz).2
    change (i,k-i)=(i,j)
    rw [show k-i=j by omega]
  exact fun i hi => (mass i hi).symm

theorem alder_convolution (A B t : ℕ) (pos : 0<t) :
    ∃z : ℕ, A^(t-1)*alderPoly A B (t+1)+B^(t+1)*z=A^(2*t-1)+B*alderPoly A B t^2 := by
  let V := range t ×ˢ range t
  let good := fun z : ℕ × ℕ => z.1+z.2∈range t
  have lo : (∑z∈V with good z,alderPair A B t z)=
      A^(t-1)*(∑k∈range t,alderTerm A B (t+1) (k+1)) := by
    rw [←sum_fiberwise_eq_sum_filter V (range t) (fun z => z.1+z.2),mul_sum]
    exact sum_congr rfl fun _ hk => alder_fiber (mem_range.mp hk)
  have dv : B^(t+1)∣∑z∈V with ¬good z,alderPair A B t z := by
    apply dvd_sum
    intro z hz
    have high : t≤z.1+z.2 := Nat.le_of_not_gt (fun h => (mem_filter.mp hz).2 (mem_range.mpr h))
    unfold alderPair alderTerm
    apply dvd_trans (pow_dvd_pow B (show t+1≤z.1+z.2+1 by omega))
    rw [pow_succ',pow_add]
    exact mul_dvd_mul (dvd_refl _) (mul_dvd_mul (dvd_mul_left _ _) (dvd_mul_left _ _))
  obtain ⟨z,hz⟩ := dv
  have eq := sum_filter_add_sum_filter_not V good (alderPair A B t)
  rw [lo,hz,alder_product] at eq
  refine ⟨z,?_⟩
  have head : A^(t-1)*alderTerm A B (t+1) 0=A^(2*t-1) := by
    rw [alderTerm,alderCatalan,one_mul,pow_zero,mul_one,←pow_add]
    congr 1
    omega
  rw [alderPoly,sum_range_succ',mul_add,head,add_right_comm,eq,add_comm]

theorem alder_bounds (n : ℕ) :
    4^n≤alderPoly 4 1 (n+1) ∧ alderPoly 4 1 (n+1)≤2*4^n := by
  induction n with
  | zero => rw [alder_one];decide
  | succ n ih =>
    obtain ⟨z,eq⟩ := alder_convolution 4 1 (n+1) (Nat.succ_pos n)
    rw [Nat.add_sub_cancel,show 2*(n+1)-1=n+n+1 by omega,pow_succ 4 (n+n),pow_add 4 n n,one_pow,one_mul,one_mul] at eq
    constructor
    · rw [alder_step,pow_succ' 4 n]
      exact le_trans (Nat.mul_le_mul_left 4 ih.1) (Nat.le_add_right _ _)
    apply Nat.le_of_mul_le_mul_left _ (show 0<4^n by positivity)
    rw [pow_succ 4 n]
    nlinarith only [eq,Nat.pow_le_pow_left ih.2 2,Nat.zero_le z]

theorem alder_cat_bound (n : ℕ) : alderCatalan n≤4^n := by
  cases n with
  | zero => rw [alderCatalan];decide
  | succ n =>
    have h := (alder_bounds (n+1)).2
    rw [alder_step,one_pow,mul_one,pow_succ] at h
    rw [pow_succ]
    have := (alder_bounds n).1
    omega

theorem alder_major (le : A≤B) (n : ℕ) :
    alderPoly A B (n+1)≤2*4^n*B^n := by
  induction n with
  | zero => rw [alder_one];norm_num
  | succ n ih =>
    rw [alder_step]
    calc
      _ ≤ B*(2*4^n*B^n)+4^(n+1)*B^(n+1) :=
        Nat.add_le_add (Nat.mul_le_mul le ih) (Nat.mul_le_mul_right _ (alder_cat_bound _))
      _ ≤ _ := by
        rw [pow_succ 4 n,pow_succ B n]
        nlinarith only [Nat.zero_le (4^n*B^n*B)]

theorem alder_small (le : A≤2^u) (pos : 0<t) (hi : 2*t<u) :
    2*alderPoly A (2^u) t≤(2^u)^t := by
  cases t with
  | zero => omega
  | succ n =>
    have h : 4^(n+1)≤2^u := by
      rw [show 4=2^2 by decide,←pow_mul]
      exact Nat.pow_le_pow_right (by decide) hi.le
    calc
      _ ≤ 2*(2*4^n*(2^u)^n) := Nat.mul_le_mul_left _ (alder_major le n)
      _ = 4^(n+1)*(2^u)^n := by rw [pow_succ 4 n];ring
      _ ≤ 2^u*(2^u)^n := Nat.mul_le_mul_right _ h
      _ = _ := (pow_succ' _ _).symm

theorem alder_seed (eq : 2^u*elmDistance f (2^a)^2+1=f*q) (ka : k≤a) :
    q*f ≡ 1+2^u*f^2 [MOD 2^k] := by
  have zero : 2^a ≡ 0 [MOD 2^k] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 ka)
  have square : elmDistance f (2^a)^2 ≡ f^2 [MOD 2^k] := by
    calc
      _ ≡ elmDistance f (2^a)^2+2*f*2^a [MOD 2^k] := by
        simpa only [mul_zero,add_zero] using (zero.symm.mul_left (2*f)).add_left (elmDistance f (2^a)^2)
      _ = f^2+(2^a)^2 := yew_square f _
      _ ≡ f^2 [MOD 2^k] := by
        simpa only [zero_pow (by decide : 2≠0),add_zero] using (zero.pow 2).add_left (f^2)
  rw [mul_comm q,←eq,add_comm]
  exact (square.mul_left _).add_left _

theorem alder_reduce (A t u k : ℕ) (pos : 0<t) (hi : k≤(t+1)*u) :
    A^(t-1)*alderPoly A (2^u) (t+1) ≡
      A^(2*t-1)+2^u*alderPoly A (2^u) t^2 [MOD 2^k] := by
  obtain ⟨z,eq⟩ := alder_convolution A (2^u) t pos
  have dv : 2^k∣(2^u)^(t+1)*z := by
    rw [←pow_mul,mul_comm u]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hi) _
  rw [←eq]
  exact (Nat.add_modEq_left_iff.mpr dv).symm

theorem alder_mod (eq : 2^u*elmDistance f (2^a)^2+1=f*q) (odd : Odd q)
    (pos : 0<t) (ka : k≤a) (hi : k≤t*u) :
    q^(2*t-1)*f ≡ alderPoly (q^2) (2^u) t [MOD 2^k] := by
  induction t generalizing k with
  | zero => omega
  | succ t ih =>
    have seed := alder_seed eq ka
    by_cases z : t=0
    · subst t
      rw [alder_one,show 2*(0+1)-1=1 by decide,pow_one]
      rw [zero_add,one_mul] at hi
      exact seed.trans (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (pow_dvd_pow 2 hi) _))
    have tp : 0<t := by omega
    rw [add_mul,one_mul] at hi
    have prev := ih tp (k:=k-u) (by omega) (by omega)
    have lift := (prev.pow 2).mul_left' (2^u)
    rw [←pow_add] at lift
    have twice := lift.of_dvd (pow_dvd_pow 2 (show k≤u+(k-u) by omega))
    have cop := (((Nat.coprime_two_left.mpr odd).pow_left k).pow_right 2).pow_right (t-1)
    apply Nat.ModEq.cancel_left_of_coprime cop.gcd_eq_one
    apply Nat.ModEq.trans _ (alder_reduce (q^2) t u k tp (by rw [add_mul,one_mul];exact hi)).symm
    calc
      _ = (q^2)^(2*t-1)*(q*f) := by
        rw [←mul_assoc,←pow_mul,←pow_add,←mul_assoc,←pow_mul,←pow_succ]
        rw [show 2*(t-1)+(2*(t+1)-1)=2*(2*t-1)+1 by omega]
      _ ≡ (q^2)^(2*t-1)*(1+2^u*f^2) [MOD 2^k] := seed.mul_left _
      _ = (q^2)^(2*t-1)+2^u*(q^(2*t-1)*f)^2 := by
        rw [←pow_mul,mul_comm 2 (2*t-1),pow_mul]
        ring
      _ ≡ _ [MOD 2^k] := twice.add_left _

theorem alder_separate (eq : 2^u*elmDistance f (2^a)^2+1=f*q) (odd : Odd q)
    (pos : 0<t) (room : t*u+2*t<a) (high : 2*t<u) :
    q^(2*t-1)*f ≠ q^(2*t-1)*2^a+alderPoly (q^2) (2^u) t := by
  let k := t*u+2*t+1
  have ka : k≤a := by unfold k;omega
  have ku : k≤(t+1)*u := by unfold k;rw [add_mul,one_mul];omega
  have next := alder_mod eq odd (Nat.succ_pos t) ka ku
  intro exactEq
  have zero : q^(2*t-1)*2^a ≡ 0 [MOD 2^k] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ ka) _)
  have now : q^(2*t-1)*f ≡ alderPoly (q^2) (2^u) t [MOD 2^k] := by
    rw [exactEq]
    exact Nat.add_modEq_right_iff.mpr (Nat.modEq_zero_iff_dvd.mp zero)
  have mul := now.mul_left (q^2)
  rw [←mul_assoc,←pow_add,show 2+(2*t-1)=2*(t+1)-1 by omega] at mul
  rw [alder_step] at next
  have dv := Nat.add_modEq_left_iff.mp (next.symm.trans mul)
  have low : 0<alderCatalan t*(2^u)^t := Nat.mul_pos (alder_pos _) (by positivity)
  have bound := Nat.le_of_dvd low dv
  have le := Nat.mul_le_mul_right ((2^u)^t) (alder_cat_bound t)
  rw [show 4=2^2 by decide,←pow_mul,←pow_mul,←pow_add,mul_comm u] at le
  rw [←pow_mul,mul_comm u] at bound
  exact (Nat.pow_lt_pow_right (by decide : 1<2)
    (show 2*t+t*u<k by unfold k;omega)).not_ge (bound.trans le)

theorem alder_distance (eq : 2^u*elmDistance f (2^a)^2+1=f*q) (odd : Odd q)
    (pos : 0<t) (room : t*u+2*t<a) (high : 2*t<u) (le : q^2≤2^u) :
    (2^u)^t≤2*q^(2*t-1)*elmDistance f (2^a) := by
  have small := alder_small le pos high
  have cong := alder_mod eq odd pos (by omega : t*u≤a) le_rfl
  have zero : q^(2*t-1)*2^a ≡ 0 [MOD 2^(t*u)] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega : t*u≤a)) _)
  have fit := cong.trans (Nat.add_modEq_right_iff.mpr (Nat.modEq_zero_iff_dvd.mp zero)).symm
  rw [←pow_mul,mul_comm u] at small ⊢
  by_contra! bad
  have h1 := Nat.mul_le_mul_left (q^(2*t-1)) (show f≤2^a+elmDistance f (2^a) by unfold elmDistance;omega)
  have h2 := Nat.mul_le_mul_left (q^(2*t-1)) (show 2^a≤f+elmDistance f (2^a) by unfold elmDistance;omega)
  rw [mul_add] at h1 h2
  rw [mul_assoc] at bad
  exact alder_separate eq odd pos room high
    (le_antisymm (fit.le_of_lt_add (by omega)) (fit.symm.le_of_lt_add (by omega)))

theorem alder_size (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (scale : 2*q≤2^u) : f≤2*2^a := by
  by_contra! high
  let E := elmDistance f (2^a)
  have m : 0<E := by unfold E elmDistance;omega
  have main : 2^u*E^2<f*q := eq.le
  have top : f≤2*E := by unfold E elmDistance;omega
  apply main.not_ge
  calc
    _ ≤ 2*E*q := Nat.mul_le_mul_right _ top
    _ = 2*q*E := by ring
    _ ≤ 2^u*E := Nat.mul_le_mul_right _ scale
    _ ≤ _ := Nat.mul_le_mul_left _ (by rw [sq];exact Nat.le_mul_of_pos_right _ m)

theorem alder_power (eq : 2^u*elmDistance f (2^a)^2+1=f*q) (odd : Odd q)
    (pos : 0<t) (room : t*u+2*t<a) (high : 2*t<u)
    (scale : 2*q≤2^u) (le : q^2≤2^u) (large : 1<q) :
    2^((2*t+1)*u)<8*q^(4*t)*2^a := by
  have gap := alder_distance eq odd pos room high le
  have cap := alder_size eq scale
  have main : 2^u*elmDistance f (2^a)^2<f*q := eq.le
  have cost : (q^(2*t-1))^2*q≤q^(4*t) := by
    rw [←pow_mul,←pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  calc
    _ = 2^u*((2^u)^t)^2 := by rw [←pow_mul,←pow_mul,←pow_add];congr 1;ring
    _ ≤ 2^u*(2*q^(2*t-1)*elmDistance f (2^a))^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left gap _)
    _ = 4*(q^(2*t-1))^2*(2^u*elmDistance f (2^a)^2) := by ring
    _ < 4*(q^(2*t-1))^2*(f*q) := Nat.mul_lt_mul_of_pos_left main (by positivity)
    _ = 4*((q^(2*t-1))^2*q)*f := by ring
    _ ≤ 4*q^(4*t)*(2*2^a) := Nat.mul_le_mul (Nat.mul_le_mul_left 4 cost) cap
    _ = _ := by ring

theorem alder_log (power : 2^x<8*q^y*2^a) (width : q≤2^w) :
    x≤a+y*w+3 := by
  have fit := Nat.mul_le_mul_right (2^a) (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left width y))
  rw [show 8=2^3 by decide,←pow_mul,←pow_add,←pow_add] at fit
  have bound := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (power.trans_le fit)
  rw [mul_comm w] at bound
  omega

theorem alder_depth (eq : 2^u*elmDistance f (2^a)^2+1=f*q) (odd : Odd q)
    (large : 1<q) (width : q≤2^w) (wide : 4*w+8≤u) (pos : 0<t) (high : 2*t<u) :
    (2*t+1)*u≤a+4*t*w+3 := by
  induction t with
  | zero => omega
  | succ i ih =>
    by_cases z : i=0
    · subst i
      have h := alder_log (yew_power large (min_le_left a u) (min_le_right a u) eq) width
      omega
    have ip : 0 < i := by omega
    have prev := ih ip (by omega)
    have step := Nat.mul_le_mul_left i wide
    have room : (i+1)*u+2*(i+1)<a := by nlinarith only [prev,step,ip]
    have scale : 2*q≤2^u := by
      have h := Nat.pow_le_pow_right (by decide : 0<2) (show w+1≤u by omega)
      rw [pow_succ] at h
      omega
    have le : q^2≤2^u := by
      have h := Nat.pow_le_pow_left width 2
      rw [←pow_mul] at h
      exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact alder_log (alder_power eq odd pos room high scale le large) width

theorem alder_optimized (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (large : 1<q) (wide : 4*Nat.clog 2 q+8≤u) :
    (2*u-1)*(u-2*Nat.clog 2 q)≤2*a+u := by
  let w := Nat.clog 2 q
  have width : q≤2^w := Nat.le_pow_clog (by decide) _
  have wp : 0<w := Nat.clog_pos (by decide) large
  change 4*w+8≤u at wide
  have odd : Odd q := by
    have dv := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : u≠0)) (elmDistance f (2^a)^2)
    apply Nat.odd_iff.mpr
    by_contra! no
    have ev : 2∣q := by omega
    have := dvd_mul_of_dvd_right ev f
    omega
  let t := (u-1)/2
  have tp : 0<t := by unfold t;omega
  have hi : 2*t<u := by unfold t;omega
  have depth := alder_depth eq odd large width wide tp hi
  have fit : 2*u-1≤4*t+3 := by unfold t;omega
  apply le_trans (Nat.mul_le_mul_right _ fit)
  have m : u-2*w+2*w=u := by omega
  change (4*t+3)*(u-2*w)≤2*a+u
  nlinarith only [depth,wp,m,congrArg (fun z => t*z) m]

#print axioms yew_square
#print axioms yew_identity
#print axioms yew_grid
#print axioms yew_power
#print axioms alder_recur
#print axioms alder_pos
#print axioms alder_step
#print axioms alder_one
#print axioms alder_product
#print axioms alder_fiber
#print axioms alder_convolution
#print axioms alder_bounds
#print axioms alder_cat_bound
#print axioms alder_major
#print axioms alder_small
#print axioms alder_seed
#print axioms alder_reduce
#print axioms alder_mod
#print axioms alder_separate
#print axioms alder_distance
#print axioms alder_size
#print axioms alder_power
#print axioms alder_log
#print axioms alder_depth
#print axioms alder_optimized

end FiveSeedForest
