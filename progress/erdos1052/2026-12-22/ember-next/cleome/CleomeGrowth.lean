import BegoniaResidue

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ce_growth (s : ℕ) (hs : 19≤s) :
    (2*s+1)*(4*s+1)*s<2^s := by
  induction s,hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    rw [pow_succ 2 s]
    nlinarith only [ih,hs,Nat.mul_le_mul_right s hs,Nat.mul_le_mul_right (s^2) hs]

theorem ce_many (bad : PoppyBad e d)
    (H : Sweetpea e d (bayWidth d) (bayHeight d) u g k q)
    (term : RdTerminal d u g q N w r m A C a b T)
    (form : e+u=2*N*u+2*w) (wu : w<u) : g<N ∧ 2*u*g<e := by
  have dist : u=elmDistance e (2*bayWidth d) := by
    have := H.lower.split
    unfold elmDistance
    omega
  have gap : g=e+4-4*bayHeight d := by have := H.grade;omega
  have top := (hb_data bad dist gap).2.1
  have gp := H.gap
  have ge : 524288≤e := by
    obtain ⟨n,S,D,free,rfl,fail⟩ := bad
    exact cassia_failure D free fail
  let s := Nat.log 2 e
  have sp : 19≤s := Nat.le_log_of_pow_le (by decide) ge
  have gs : g≤s := by unfold s;omega
  have low : g<N := by
    by_contra! no
    have small := term.small
    have total := term.total
    have bound : u<(4*N+1)*g := by
      rw [add_mul,mul_assoc,one_mul]
      rcases term.side with ⟨_,eq,_⟩|⟨_,eq,_⟩ <;> omega
    have cap : e<2^s := calc
      _ < (2*N+1)*u := by nlinarith only [form,wu]
      _ ≤ (2*s+1)*((4*s+1)*s) := by
        have ucap : u≤(4*s+1)*s := bound.le.trans (Nat.mul_le_mul (by omega) gs)
        exact Nat.mul_le_mul (by omega) ucap
      _ < _ := by rw [←mul_assoc];exact ce_growth s sp
    exact cap.not_ge (Nat.pow_log_le_self _ (by omega))
  have up := H.odd.pos
  exact ⟨low,by nlinarith only [form,Nat.mul_le_mul_right u (show g+1≤N from low),
    up,Nat.zero_le w]⟩

theorem ce_long (H : RdTerminal d u g q N w r m A C a b T)
    (form : e+u=2*N*u+2*w) (up : 0<u) (wu : w<u)
    (gp : 3≤g) (many : 2*u*g<e) (pp : 0<p)
    (cut : min t m≤A+N*p) (long : u≤4*t) :
    2*u^2+u*min (4*t) u+12*u*r<(3*e+u)*g+4*u*((2*N+1)*p) := by
  have direct := bg_direct H form up cut long
  have le : e≤u*(2*N+1) := by nlinarith only [form,wu]
  have cmp : 3*u*max g p≤e*p+u*g := by
    rcases le_total g p with h|h
    · rw [max_eq_right h]
      have := Nat.mul_le_mul_left (2*u) gp
      nlinarith only [Nat.mul_le_mul_right p (by omega : 3*u≤e),Nat.zero_le (u*g)]
    rw [max_eq_left h]
    nlinarith only [many,Nat.mul_le_mul_left e (show 1≤p from pp)]
  rw [min_eq_right long]
  nlinarith only [direct,cmp,Nat.mul_le_mul_right p le]

theorem ce_width (bad : PoppyBad e d)
    (H : Sweetpea e d (bayWidth d) (bayHeight d) u g k q) :
    g<bayWidth d/u+1 ∧ 2*u*g<e := by
  obtain ⟨m,A,C,a,b,T,term⟩ := rd_data (P:=1) (Q:=1) (r:=0) bad H
    (.inl (by simpa using H.upper.le)) (by decide) (by simp)
  exact ce_many bad H term (by nlinarith only [H.lower.split,Nat.mod_add_div (bayWidth d) u])
    (Nat.mod_lt _ H.odd.pos)

#print axioms ce_growth
#print axioms ce_many
#print axioms ce_long
#print axioms ce_width

end FiveSeedForest
