import QuisqualisFactor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def qisRun : ℕ → ℕ → Bool
  | 0,c => pavOK c && (c != 0 && c%2145 == 0)
  | r+1,c => pavOK c && ((c != 0 && c%2145 == 0) ||
      [0,1].any fun b => qisRun r (2*c+b))

theorem qis_check : qisRun 25 0=false := by decide +kernel

theorem qis_path (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (ph : bayHeight d%60=1) (start : 2 ≤ i)
    (le : i≤k) (deep : k≤m) (pos : 0<pavC d k) (ev : pavC d k%2145=0)
    (r : ℕ) (reach : k ≤ i+r) : qisRun r (pavC d i)=true := by
  induction r generalizing i with
  | zero =>
    have ik : i=k := by omega
    subst i
    simp only [qisRun,pav_ok bad H ph start deep,Bool.true_and,Bool.and_eq_true,
      bne_iff_ne,beq_iff_eq,ne_eq]
    exact ⟨by omega,ev⟩
  | succ r ih =>
    rw [qisRun,Bool.and_eq_true,Bool.or_eq_true]
    refine ⟨pav_ok bad H ph start (le.trans deep),?_⟩
    by_cases ik : i=k
    · subst i
      left
      simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq,ne_eq]
      exact ⟨by omega,ev⟩
    obtain ⟨b,hb,eq⟩ := pav_child bad H (show i+1≤m by omega)
    refine Or.inr (List.any_eq_true.mpr ⟨b,hb,?_⟩)
    rw [←eq]
    exact ih (by omega) (by omega) (by omega)

theorem qis_cut (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t)
    (short : t≤a+25) (wide : t+11≤2*a+2) (cap : a≤t-1) :
    2^a*(2^bayWidth d-d)<(2^(a+1)-1)*2^(bayWidth d-bayHeight d) := by
  have off := H.offset
  have ou := H.ou
  apply pav_upper bad H (by omega)
  intro zero
  have ph := pav_phase bad H zero (by omega) (by omega)
  obtain ⟨pos,dv⟩ := qis_multiple bad H tp (by omega) cap zero wide
  have path := qis_path bad H ph (by omega : 2≤a) (by omega : a≤t) (by omega) pos
    (Nat.mod_eq_zero_of_dvd dv) 25 short
  rw [zero,qis_check] at path
  contradiction

#print axioms qis_check
#print axioms qis_path
#print axioms qis_cut

end FiveSeedForest
