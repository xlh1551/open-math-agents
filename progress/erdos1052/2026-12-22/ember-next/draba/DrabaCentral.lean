import CleomeGrowth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {J : ℕ}

structure DrBad (e d u g k q N w r m A C a b T p t J h : ℕ) : Prop where
  bad : PoppyBad e d
  sweet : Sweetpea e d (bayWidth d) (bayHeight d) u g k q
  term : RdTerminal d u g q N w r m A C a b T
  large : 2*g<u
  form : e+u=2*N*u+2*w
  wu : w<u
  cut : min t m≤A+N*p
  cost : J=2*(N*p)+p
  pos : 0<p
  precision : h+J=t
  low : 3≤h
  short : 4*t≤u
  fail : (3*e+u)*g≤2*u^2+4*u*h+12*u*r

theorem dr_balance (R : DrBad e d u g k q N w r m A C a b T p t J h) (eq : V=A+C) :
    3*V*u+3*w*g≤u^2+2*h*u+u*g ∧ 2*g<J ∧ 2*V+J<u ∧ t<m := by
  have up := R.sweet.odd.pos
  have total := R.term.total
  have half := R.term.half
  have wt := R.wu
  have balance : 3*V*u+3*w*g≤u^2+2*h*u+u*g := by
    nlinarith only [R.fail,congrArg (· *g) R.form,congrArg (· *u) total,congrArg (· *u) eq]
  have ng := (ce_many R.bad R.sweet R.term R.form wt).1
  have jp := R.cost
  have pp := R.pos
  have jp' := Nat.mul_le_mul_left N (show 1≤p from pp)
  have jg : 2*g<J := by omega
  have short := R.short
  have prec := R.precision
  have top : 3*V≤u+2*h+g := by
    apply Nat.le_of_mul_le_mul_right _ up
    nlinarith only [balance,Nat.zero_le (w*g)]
  have slim : 2*V+J<u := by omega
  refine ⟨balance,jg,slim,?_⟩
  by_contra! no
  have cut := R.cut
  have one := R.term.one
  rcases R.term.side with ⟨hw,ha,_⟩|⟨hw,ha,_⟩
  · omega
  have sharp : 6*V+g≤2*u+4*h := by
    apply Nat.le_of_mul_le_mul_right _ up
    nlinarith only [balance,Nat.mul_le_mul_right g (show u≤2*w by omega)]
  omega

theorem dr_center (R : DrBad e d u g k q N w r m A C a b T p t J h) (eq : V=A+C) :
    u≤3*m+2 ∧ 3*V≤u+2*h ∧ V-m+J≤min t (u-2*m) := by
  obtain ⟨bal,jg,slim,tm⟩ := dr_balance R eq
  have prec := R.precision
  have jp := R.cost
  have lo := R.low
  have cut := R.cut
  have up := R.sweet.odd.pos
  have mid : u≤3*m+2 := by
    by_contra! far
    have fit := R.term.far (by omega) (by omega)
    rcases R.term.side with ⟨hw,ha,_⟩|⟨hw,ha,_⟩
    · have bound : 3*V≤u+2*h+g := by
        apply Nat.le_of_mul_le_mul_right _ up
        nlinarith only [bal,Nat.zero_le (w*g)]
      omega
    have bound : 3*V+g≤u+2*h := by
      apply Nat.le_of_mul_le_mul_right _ up
      nlinarith only [bal,Nat.mul_le_mul_right g (show 2*u≤3*w by omega)]
    omega
  have mw : m≤w := by
    have := R.term.half
    rcases R.term.side with ⟨hw,_⟩|⟨hw,_⟩ <;> omega
  have cap : 3*V≤u+2*h := by
    by_contra! no
    nlinarith only [bal,R.large,Nat.mul_le_mul_right g (show u≤3*w+2 by omega),
      Nat.mul_le_mul_right u (show u+2*h+1≤3*V from no)]
  have sm := R.term.small
  omega

theorem dr_witness {P Q : ℕ} (bad : PoppyBad e d)
    (H : Sweetpea e d (bayWidth d) (bayHeight d) u g k q)
    (large : 2*g<u) (weight : MuWeight P Q q k g) (qp : 0<Q)
    (saving : 2^r*Q^(bayWidth d/u-1)≤P^(bayWidth d/u-1))
    (np : N=bayWidth d/u+1) (cost : J=(2*N+1)*p) (pp : 0<p)
    (cut : ∀ {w m A C a b T}, RdTerminal d u g q N w r m A C a b T →
      min t m≤A+N*p)
    (fail : (3*e+u)*g+4*u*J≤2*u^2+u*min (4*t) u+12*u*r) :
    ∃ w m A C a b T h, DrBad e d u g k q N w r m A C a b T p t J h := by
  obtain ⟨m,A,C,a,b,T,term⟩ := rd_data bad H weight qp saving
  rw [←np] at term
  have form : e+u=2*N*u+2*(bayWidth d%u) := by
    rw [np]
    nlinarith only [H.lower.split,Nat.mod_add_div (bayWidth d) u]
  have up := H.odd.pos
  have wu := Nat.mod_lt (bayWidth d) up
  have many := (ce_many bad H term form wu).2
  have short : 4*t<u := by
    by_contra! long
    have gain := ce_long term form up wu H.gap many pp (cut term) long
    rw [←cost] at gain
    exact gain.not_ge fail
  rw [min_eq_left short.le] at fail
  have val := sd_order H rfl
  have prior := za_combined bad H large weight qp saving
  have low : J+3<t := by
    by_contra! no
    nlinarith only [prior,fail,Nat.mul_le_mul_left u
      (show t≤J+padicValNat 2 (d-1) by omega)]
  refine ⟨_,m,A,C,a,b,T,t-J,bad,H,term,large,form,wu,cut term,?_,pp,
    by omega,by omega,short.le,?_⟩
  · rw [cost];ring
  nlinarith only [fail,congrArg (· *u) (Nat.sub_add_cancel (show J≤t by omega))]

#print axioms dr_balance
#print axioms dr_center
#print axioms dr_witness

end FiveSeedForest
