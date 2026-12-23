import RuelliaScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def rllSum (x : ℕ) : Prop := x≠11 ∧ x≠12 ∧ x≠13

structure Rll (C S : ℕ → ℕ) (l : ℕ) : Prop where
  first : C 1=1
  step : ∀ i, i+1≤l → (C (i+1)=2*C i ∨ C (i+1)=2*C i+1) ∧ 2*S i≤S (i+1)
  digits : ∀ i, i≤l → endiveDigit (C i%15)=true
  sums : ∀ i, i≤l → rllSum (S i%15)
  lo : ∀ i, i≤l → (2*C i+rllBit (C i))^2<4*2^i*(S i+2)
  hi : ∀ i, i≤l → 2^i*S i<(C i+1)^2
  last : 2^l*(S l+1)<(C l+1)^2 ∧ endiveDigit (S l%15)=true

theorem rll_sum (cd : endiveDigit (c%15)=true) (yd : endiveDigit (y%15)=true)
    (md : s%15=(c+y)%15) : rllSum (s%15) := by
  simp only [endiveDigit,Bool.or_eq_true,beq_iff_eq] at cd yd
  unfold rllSum
  rw [md,Nat.add_mod]
  rcases cd with ((h|h)|h)|h <;> rcases yd with ((z|z)|z)|z <;> rw [h,z] <;> decide

def rllS (d q m k : ℕ) := jsnBottom q m k+pavC d k-2^k

theorem rll_line (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t)
    (floor : t/2≤a) (cap : a≤t-1) (zero : pavC d a=0) (tk : t≤k) (deep : k≤m) :
    jsnBottom q m k+pavC d k=2^k+rllS d q m k ∧
    jsnBottom q m k%15=(2^k+pavY d m k)%15 := by
  induction k,tk using Nat.le_induction with
  | base =>
    have room := qis_room bad H tp floor cap zero
    have ds := (show t+1≤2*a+2 by omega)
    have more := ds.trans room.le
    have line := pav_line bad H tp floor cap zero
    obtain ⟨_,cc,_,yy⟩ := qis_double bad H tp floor cap zero ds more
    rw [pow_one] at cc yy
    have c0 := (pav_double (pav_digit bad H (by omega) deep)
      (pav_digit bad H (by omega) more) cc).1
    have dc : endiveDigit (pavY d m t%15)=true := endive_digit H.band.legal _
    have dy : endiveDigit (pavY d m (t+1)%15)=true := endive_digit H.band.legal _
    have y0 := (pav_double dc dy yy).1
    unfold rllS
    omega
  | succ i it ih =>
    obtain ⟨line,md⟩ := ih (by omega)
    obtain ⟨b,_,nb,yb⟩ := pav_copy H (by omega) deep
    obtain ⟨z,_,cz⟩ := pav_child bad H deep
    unfold rllS at *
    rw [pow_succ']
    omega

theorem rll_grow (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t)
    (floor : t/2≤a) (cap : a≤t-1) (zero : pavC d a=0) (tk : t≤k) (deep : k+1≤m) :
    2*rllS d q m k≤rllS d q m (k+1) := by
  have line := (rll_line bad H tp floor cap zero tk (by omega)).1
  obtain ⟨b,_,nb,_⟩ := pav_copy H (by omega) deep
  obtain ⟨z,_,cz⟩ := pav_child bad H deep
  unfold rllS at *
  rw [pow_succ']
  omega

#print axioms rll_sum
#print axioms rll_line
#print axioms rll_grow

end FiveSeedForest
