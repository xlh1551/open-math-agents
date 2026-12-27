import UrospermumQuotient

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D F K L M P R T X Y a b c d e f h i j k n o p q r s u v w x y : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem uro_side (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d)) :
    ∃ q C, KalmiaSide e d (bayWidth d) (bayHeight d) u q C := by
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  obtain ⟨q,C,k,side,_⟩ := dill_data D free fail
  exact ⟨q,C,dist.symm ▸ side⟩

theorem uro_data {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p*r) (proper : 1<r) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let u := elmDistance e (2*j)
    2*j≤e → 2^u<2*p → 2^r<2*p → r*2^u≤256*p →
      4*bayHeight d+Nat.log 2 e≤e+15 := by
  intro e j u low du cap prod
  by_contra! fail
  have bad : PoppyBad e d := ⟨n,S,D,free,rfl,fail⟩
  obtain ⟨q,C,side⟩ := uro_side (u:=u) bad rfl
  have cc : C=1 := by
    rcases side with ⟨rfl,_⟩|⟨_,f,a,_,above⟩
    · rfl
    have split : e=a+j := above.split
    have lt : a<j := above.lt
    omega
  have pos := (uro_quotient (K:=0) bad rfl side pp fac proper (by omega)
    (by simpa using du) (by simpa [cc] using cap) (by simpa using prod)).1
  omega

theorem uro_log_data {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p*r) (proper : 1<r) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let u := elmDistance e (2*j)
    2*j≤e → u≤Nat.log 2 p → r≤Nat.log 2 p → r≤256 →
      4*bayHeight d+Nat.log 2 e≤e+15 := by
  intro e j u low du cap small
  have le := Nat.pow_log_le_self 2 pp.ne_zero
  have dp := (Nat.pow_le_pow_right (by decide : 0<2) du).trans le
  have rp := (Nat.pow_le_pow_right (by decide : 0<2) cap).trans le
  have pos := pp.pos
  exact uro_data D free pp fac proper low (dp.trans_lt (by omega)) (rp.trans_lt (by omega))
    (Nat.mul_le_mul small dp)

def UroFamily (B e j : ℕ) : Prop :=
  ∃ p r : ℕ, p.Prime ∧ e=p*r ∧ 1<r ∧
    elmDistance e (2*j)+Nat.log 2 r≤Nat.log 2 p+B ∧
    r+Nat.log 2 r≤Nat.log 2 p+B ∧
    elmDistance e (2*j)+3*Nat.log 2 r≤Nat.log 2 p+2*B+7 ∧
    (2*j≤e ∨ elmDistance e (2*j)+r+Nat.log 2 r≤Nat.log 2 p+B)

#print axioms uro_side
#print axioms uro_data
#print axioms uro_log_data

end FiveSeedForest
