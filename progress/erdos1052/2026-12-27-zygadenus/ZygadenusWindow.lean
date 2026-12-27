import ZygadenusBound
import ZygadenusNegative
import ZygadenusCap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P Q W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

def ZygPositive (e j g p r t u : ℕ) : Prop :=
  (2*j≤e → ZygCheck g p r u 1 (2^t) (2^(t/2+(u+3)/2)) (2^42)) ∧
  (e<2*j → ZygCheck g p r u 1 (2^(t+u)) (2^(t/2+(u+3)/2)) (2^36*2^u))

def ZygNegative (e j g p r t u : ℕ) : Prop :=
  (2*j≤e → ZygCheck g p r u (2^t) 1 (2^(t/2+(u+3)/2)) (2^42)) ∧
  (e<2*j → ZygCheck g p r u (2^(t-u)) (2^(u-t))
    (2^(((t-u)+(u-t))/2+1)) (2^36*2^u))

theorem zyg_no_positive (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (pp : p.Prime) (fac : e=p*r) (per : L=p-1 ∨ ∃ D, WhgPeriod p D L)
    (shift : r=m*L+t) (align : g=1 ∨ g=15 ∧ YblAligned e p t)
    (test : ZygPositive e (bayWidth d) g p r t u) : False := by
  have hg : g=1 ∨ g=15 := align.imp_right And.left
  have cap : 2^t≤2^42+120*p := by
    rcases le_or_gt (2*bayWidth d) e with low|up
    · exact zyg_reverse hg (test.1 low)
    exact zyg_cap hg (test.2 up)
  have record := zyg_positive bad dist pp fac per shift align cap
  rcases le_or_gt (2*bayWidth d) e with low|up
  · exact zyg_contra bad fac (by decide) (record.1 low) (test.1 low)
  exact zyg_contra bad fac (by decide) (record.2 up) (test.2 up)

theorem zyg_no_negative (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (pp : p.Prime) (fac : e=p*r) (per : L=p-1 ∨ ∃ D, WhgPeriod p D L)
    (shift : r+t=m*L) (align : g=1 ∨ g=15 ∧ YblAligned (e+t) p 0)
    (test : ZygNegative e (bayWidth d) g p r t u) : False := by
  have record := zyg_negative bad dist pp fac per shift align
  rcases le_or_gt (2*bayWidth d) e with low|up
  · exact zyg_contra bad fac (by positivity) (record.1 low) (test.1 low)
  exact zyg_contra bad fac (by positivity) (record.2 up) (test.2 up)

theorem zyg_point {S : Finset ℕ} (H : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p*r) (per : L=p-1 ∨ ∃ D, WhgPeriod p D L) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let u := elmDistance e (2*j)
    ((r=m*L+t ∧ (g=1 ∨ g=15 ∧ YblAligned e p t) ∧ ZygPositive e j g p r t u) ∨
     (r+t=m*L ∧ (g=1 ∨ g=15 ∧ YblAligned (e+t) p 0) ∧ ZygNegative e j g p r t u)) →
      4*bayHeight d+Nat.log 2 e≤e+15 := by
  intro e j u win
  by_contra! miss
  have bad : PoppyBad e d := ⟨n,S,H,free,rfl,miss⟩
  rcases win with ⟨shift,align,test⟩|⟨shift,align,test⟩
  · exact zyg_no_positive bad rfl pp fac per shift align test
  exact zyg_no_negative bad rfl pp fac per shift align test

#print axioms zyg_no_positive
#print axioms zyg_no_negative
#print axioms zyg_point

end FiveSeedForest
