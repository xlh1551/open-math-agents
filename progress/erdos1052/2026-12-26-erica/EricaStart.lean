import DaphneBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def ErcResidues (t e r C B : ℕ) : Prop :=
  (t%4=3 → e%4=3 →
    (r%15=0 ∧ C%15=3 ∧ B%15=0) ∨ (r%15=3 ∧ C%15=0 ∧ B%15=3)) ∧
  (t%4=0 → e%4=1 →
    (r%15=0 ∧ C%15=7 ∧ B%15=0) ∨ (r%15=7 ∧ C%15=0 ∧ B%15=7)) ∧
  (t%4=3 → e%4=1 → r%15=3 ∧ C%15=0 ∧ B%15=0)

theorem erc_residues (tp : 68≤t) (sum : C+(r+1)=2^(t-1))
    (sh : (B+2*(2^(e%4)+1))%15=(8*2^(t-2)+(2^(t-2)+r))%15)
    (zero : C%15=0 ∨ B%15=0) : ErcResidues t e r C B := by
  have cy := nerine_cycle (t-2)
  rw [show (2:ℕ)^(t-1)=2*2^(t-2) by rw [←pow_succ',show t-2+1=t-1 by omega]] at sum
  refine ⟨?_,?_,?_⟩
  · intro tr er
    rw [show (t-2)%4=1 by omega,pow_one] at cy
    rw [er,show (2:ℕ)^3=8 by decide] at sh
    omega
  · intro tr er
    rw [show (t-2)%4=2 by omega,show (2:ℕ)^2=4 by decide] at cy
    rw [er,pow_one] at sh
    omega
  intro tr er
  rw [show (t-2)%4=1 by omega,pow_one] at cy
  rw [er,pow_one] at sh
  omega

theorem erc_start (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 68≤t)
    (head : jsnTop d (bayWidth d) (bayHeight d) k=2^k)
    (ah : t/2≤k) (cap : k≤t-1) (fit : t-1≤k+w) :
    ∃ r, 0<r ∧ r<2^w ∧ jsnBottom q m t=2^(t-2)+r ∧
      pavC d (t-1)+(r+1)=2^(t-1) ∧ ErcResidues t e r (pavC d (t-1)) (pavY d m t) := by
  have mt : t≤m := by have := H.offset;have := H.ou;omega
  have size := (nym_data bad H).2.1
  obtain ⟨r,top,hi⟩ := spn_above (k:=t-1) (a:=k)
    (D:=2^bayWidth d-d) (l:=bayWidth d-bayHeight d) head cap (by omega)
  change jsnTop d (bayWidth d) (bayHeight d) (t-1)=2^(t-1)+r at top
  have lo : 0<r := by
    have miss := dph_miss bad H tp
    omega
  have bound := hi.trans_le (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show t-1-k≤w by omega))
  have line := (spn_start bad H head (by omega) ah cap).1
  have zero := spn_zero bad H (by omega) le_rfl mt line
  have val := pav_sum bad H (show t-1≤m by omega)
  rw [top,pow_succ' 2 (t-1)] at val
  have sum : pavC d (t-1)+(r+1)=2^(t-1) := by omega
  have two : 2^(t-1)=2*2^(t-2) := by rw [←pow_succ',show t-2+1=t-1 by omega]
  have bot : jsnBottom q m t=2^(t-2)+r := by omega
  have sh := spn_shift H (by omega)
  rw [bot] at sh
  exact ⟨r,lo,bound,bot,sum,erc_residues tp sum sh zero⟩

theorem erc_high (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (mt : t≤m) (sum : pavC d (t-1)+(r+1)=2^(t-1)) (le : i+2≤t-1) :
    vscDigit (pavC d (t-1)%15+9) (2^i) (2^i-1-r%2^i)=true := by
  have dg := pav_digit bad H (k:=t-1-i) (by omega) (by omega)
  rw [←wlw_div bad H (l:=t-1) (by omega) (by omega : i≤t-1)] at dg
  simp only [endiveDigit,Bool.or_eq_true,beq_iff_eq] at dg
  have dn : 2^i∣pavC d (t-1)+(r+1) := by
    rw [sum]
    exact pow_dvd_pow 2 (by omega)
  rw [←wlw_complement (by positivity) dn]
  exact vsc_digit (by omega) (by tauto)

theorem erc_low (H : EndiveRecord e d j h u g m t f x q) (i : ℕ) :
    vscDigit (pavY d m t%15+9) (2^i) (pavY d m t%2^i)=true := by
  have digit := nerine_prefix H.band.legal (m-t+i)
  rw [pow_add,←Nat.div_div_eq_div_mul] at digit
  exact vsc_digit (by omega) digit

#print axioms erc_residues
#print axioms erc_start
#print axioms erc_high
#print axioms erc_low

end FiveSeedForest
