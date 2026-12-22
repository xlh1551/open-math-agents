import SedumData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure TrBad (e d u g k q N w r m A C a b T l s : ℕ) : Prop where
  bad : PoppyBad e d
  sweet : Sweetpea e d (bayWidth d) (bayHeight d) u g k q
  term : RdTerminal d u g q N w r m A C a b T
  large : 2*g<u
  form : e+u=2*N*u+2*w
  scale : s=Nat.log 2 e
  order : l=padicValNat 2 (d-1)
  fail : (3*e+u)*g≤2*u^2+4*u*l+12*u*r

theorem tr_witness {P Q : ℕ} (bad : PoppyBad e d)
    (H : Sweetpea e d (bayWidth d) (bayHeight d) u g k q)
    (large : 2*g<u) (weight : MuWeight P Q q k g) (qp : 0<Q)
    (saving : 2^r*Q^(bayWidth d/u-1)≤P^(bayWidth d/u-1))
    (val : l=padicValNat 2 (d-1)) (log : s=Nat.log 2 e)
    (fail : (3*e+u)*g≤2*u^2+4*u*l+12*u*r) :
    ∃N w m A C a b T,TrBad e d u g k q N w r m A C a b T l s := by
  obtain ⟨m,A,C,a,b,T,t⟩ := rd_data bad H weight qp saving
  refine ⟨_,_,m,A,C,a,b,T,bad,H,t,large,?_,log,val,fail⟩
  have eq := Nat.mod_add_div (bayWidth d) u
  nlinarith only [eq,H.lower.split]

theorem tr_base (R : TrBad e d u g k q N w r m A C a b T l s) :
    3≤l ∧ 4*l<u+g ∧ 19≤s ∧ 3≤g ∧ g+12≤s ∧ 2*m<u := by
  have H := R.sweet
  have dp := H.lower.big
  have val := R.order
  have hit : 2^l∣d-1 := (padicValNat_dvd_iff_le (by omega : d-1≠0)).mpr val.le
  have height := glad_bound R.bad H hit
  have low := sd_order H val
  have gp := H.gap
  have kg := H.scale
  have large := R.large
  have odd := Nat.odd_iff.mp H.odd
  have half := R.term.half
  have log := R.scale
  have big : 524288≤e := by
    obtain ⟨n,S,D,free,rfl,fail⟩ := R.bad
    exact cassia_failure D free fail
  have sp : 19≤Nat.log 2 e := Nat.le_log_of_pow_le (by decide) big
  have dist : u=elmDistance e (2*bayWidth d) := by unfold elmDistance;have := H.lower.split;omega
  have gap : g=e+4-4*bayHeight d := by have := H.grade;omega
  have cap := (hb_data R.bad dist gap).2.1
  omega

theorem tr_balance (R : TrBad e d u g k q N w r m A C a b T l s)
    (eq : V=A+C) :
    (w=m → 3*V*u+3*m*g≤u^2+2*l*u+u*g ∧ 2*V*u+2*m*g<u^2+u*g) ∧
    (w+m=u → 3*V*u+2*u*g≤u^2+2*l*u+3*m*g ∧ 2*V*u+u*g<u^2+2*m*g) := by
  have lt := (tr_base R).2.1
  have up := R.sweet.odd.pos
  have tot : V+2*r=N*g := eq.symm ▸ R.term.total
  have base : 3*V*u+3*w*g≤u^2+2*l*u+u*g := by
    nlinarith only [R.fail,congrArg (· *g) R.form,congrArg (· *u) tot]
  have second : 2*V*u+2*w*g<u^2+u*g := by
    nlinarith only [base,Nat.mul_lt_mul_of_pos_right lt up]
  constructor
  · rintro rfl
    exact ⟨base,second⟩
  intro side
  have sum := congrArg (· *g) side
  constructor <;> nlinarith only [sum,base,second]

theorem tr_shape (R : TrBad e d u g k q N w r m A C a b T l s)
    (eq : V=A+C) :
    2*V<u+g ∧ V+m<u ∧ 4*A<3*m ∧ A<m ∧ (w=m → 4*A<2*m) := by
  obtain ⟨_,_,_,gp,_,half⟩ := tr_base R
  have large := R.large
  have top : 2*V*u<u^2+(u-2*m)*g := by
    have aux := congrArg (· *g) (Nat.sub_add_cancel half.le)
    rcases R.term.side with ⟨h,_⟩|⟨h,_⟩
    · nlinarith only [aux,((tr_balance R eq).1 h).2]
    nlinarith only [aux,((tr_balance R eq).2 h).2,Nat.zero_le ((u-2*m)*g)]
  have bound : 2*V<u+g := by
    have cmp : 2*V*u<(u+g)*u := by
      nlinarith only [top,Nat.mul_le_mul_right g (Nat.sub_le u (2*m))]
    exact Nat.lt_of_mul_lt_mul_right cmp
  have inside : V+m<u := by
    have less := Nat.mul_lt_mul_of_pos_left (by omega : g<u)
      (Nat.sub_pos_of_lt half)
    have aux := congrArg (· *u) (Nat.sub_add_cancel half.le)
    have cmp : (V+m)*u<u*u := by nlinarith only [top,less,aux]
    exact Nat.lt_of_mul_lt_mul_right cmp
  refine ⟨bound,inside,?_⟩
  rcases R.term.side with ⟨h,ha,_⟩|⟨h,ha,_⟩
  · omega
  have tight : 4*A*u<3*m*u := by
    nlinarith only [congrArg (· *u) ha,congrArg (· *u) eq,((tr_balance R eq).2 h).2,
      Nat.mul_le_mul_left m large.le]
  have lt : 4*A<3*m := Nat.lt_of_mul_lt_mul_right tight
  omega

theorem tr_log (s : ℕ) (big : 19≤s) : (37*s)^2<2^s ∧ 2*(45*s)^2<3*2^s := by
  induction s,big using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    rw [pow_succ 2 s]
    have step : (s+1)^2≤2*s^2 := by nlinarith
    constructor <;> nlinarith only [step,ih.1,ih.2]

theorem tr_growth (R : TrBad e d u g k q N w r m A C a b T l s) :
    45*s<u ∧ 3*e<2*u^2 ∧ N≤2^s := by
  obtain ⟨_,_,sp,gp,top,half⟩ := tr_base R
  have shape := (tr_shape R rfl).1
  have large := R.large
  have up := R.sweet.odd.pos
  have lower := R.term.lower
  have wu : w<u := by
    have := (tr_shape R rfl).2.2.2.1
    rcases R.term.side with ⟨h,_⟩|⟨h,_⟩ <;> omega
  have cap : e<(2*N+1)*u := by
    nlinarith only [R.form,wu]
  have tot : 2*e<(u+g+2)*u := by
    have slim : 2*(2*N+1)≤u+g+2 := by omega
    nlinarith only [cap,Nat.mul_le_mul_right u slim]
  have eh : e<u^2 := by
    nlinarith only [tot,Nat.mul_le_mul_right u (by omega : u+g+2≤2*u)]
  have pow : 2^s≤e := by
    rw [R.scale]
    exact Nat.pow_log_le_self _ (by have := (quill_facts R.bad).2.2.1;omega)
  obtain ⟨first,second⟩ := tr_log s sp
  have start : 37*s<u := by
    exact (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ)≠0)).mp
      ((first.trans_le pow).trans eh)
  have sq : 3*e<2*u^2 := by
    have slim : 3*(u+g+2)≤4*u := by omega
    nlinarith only [tot,Nat.mul_le_mul_right u slim]
  have endval : 45*s<u := by
    by_contra! no
    nlinarith only [sq,second,pow,Nat.pow_le_pow_left no 2]
  refine ⟨endval,sq,?_⟩
  have upper := Nat.lt_pow_succ_log_self (by decide : 1<2) e
  rw [←R.scale,pow_succ] at upper
  have eq := R.form
  have near : 146*u<e := by
    have := (quill_facts R.bad).2.2.2.1
    unfold elmDistance at this
    have := R.sweet.lower.split
    omega
  nlinarith only [eq,near,upper,Nat.zero_le w,Nat.mul_le_mul_left (2*N) (by omega : 2≤u)]

#print axioms tr_witness
#print axioms tr_base
#print axioms tr_balance
#print axioms tr_shape
#print axioms tr_log
#print axioms tr_growth

end FiveSeedForest
