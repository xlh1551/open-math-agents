import PavoniaCarry

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def pavPhase (l : ℕ) : Bool :=
  [3,4,11,12].all fun i => nymHigh l i (2^(i+1)-1)

theorem pav_phase_check : ∀ l : Fin 60, l.val%4=1 → pavPhase l.val=true → l.val=1 := by
  decide +kernel

theorem pav_phase (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (zero : pavC d a=0) (low : 12≤a)
    (deep : a≤m) : bayHeight d%60=1 := by
  have hp := (nym_data bad H).2.2
  apply pav_phase_check ⟨bayHeight d%60,by omega⟩ (show bayHeight d%60%4=1 by omega)
  rw [pavPhase,List.all_eq_true]
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  have z := pav_below bad H deep zero (by omega : i≤a)
  have eq := pav_sum bad H (show i≤m by omega)
  rw [show 2^(i+1)-1=jsnTop d (bayWidth d) (bayHeight d) i by omega]
  exact nym_high bad H rfl (by omega)

def pavOK (c : ℕ) : Bool :=
  endiveDigit (c%15) && ((c+1)%7 != 0) && ((c+1)%31 != 0)

def pavRun : ℕ → ℕ → Bool
  | 0,c => pavOK c && (c != 0 && c%2 == 0)
  | r+1,c => pavOK c && ((c != 0 && c%2 == 0) ||
      [0,1].any fun b => pavRun r (2*c+b))

theorem pav_check : pavRun 12 0=false := by decide +kernel

theorem pav_ok (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (ph : bayHeight d%60=1) (start : 2≤k)
    (deep : k≤m) : pavOK (pavC d k)=true := by
  have eq := pav_sum bad H deep
  have h := nym_high bad H ph.symm deep
  rw [nymHigh,List.all_eq_true] at h
  have a := h 7 (by simp)
  have b := h 31 (by simp)
  simp only [Bool.not_eq_true',beq_eq_false_iff_ne,add_comm 1 k] at a b
  simp only [pavOK,Bool.and_eq_true,bne_iff_ne,ne_eq]
  exact ⟨⟨pav_digit bad H start deep,by omega⟩,by omega⟩

theorem pav_path (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (ph : bayHeight d%60=1) (start : 2 ≤ i)
    (le : i≤k) (deep : k≤m) (pos : 0<pavC d k) (ev : pavC d k%2=0)
    (r : ℕ) (reach : k ≤ i+r) : pavRun r (pavC d i)=true := by
  induction r generalizing i with
  | zero =>
    have ik : i=k := by omega
    subst i
    simp only [pavRun,pav_ok bad H ph start deep,Bool.true_and,Bool.and_eq_true,
      bne_iff_ne,beq_iff_eq,ne_eq]
    exact ⟨by omega,ev⟩
  | succ r ih =>
    rw [pavRun,Bool.and_eq_true,Bool.or_eq_true]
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

theorem pav_cut (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t) :
    2^(t-11)*(2^bayWidth d-d)<(2^(t-11+1)-1)*2^(bayWidth d-bayHeight d) := by
  have off := H.offset
  have ou := H.ou
  have deep : t-11≤m := by omega
  apply pav_upper bad H deep
  intro zero
  have ph := pav_phase bad H zero (by omega) deep
  obtain ⟨k,lo,hi,km,pos,ev⟩ := pav_turn bad H tp (by omega) (by omega) zero
  have path := pav_path bad H ph (by omega : 2≤t-11) (by omega : t-11≤k) km pos ev 12 (by omega)
  rw [zero,pav_check] at path
  contradiction

theorem pav_strong (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t)
    (outside : ¬(bayHeight d%60=1 ∧ u%4=1 ∧ ((t%4=1 ∧ e%4=1) ∨ (t%4=0 ∧ e%4=3)))) :
    2^(t/2)*(2^bayWidth d-d)<(2^(t/2+1)-1)*2^(bayWidth d-bayHeight d) := by
  have off := H.offset
  have deep : t/2≤m := by omega
  apply pav_upper bad H deep
  intro zero
  exact outside ⟨pav_phase bad H zero (by omega) deep,pav_phases bad H tp le_rfl (by omega) zero⟩

open FiveNoFive FiveSuccessorCatalog

theorem pav_width {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d) :
    let δ := 2*padicValNat 2 n-(4*bayHeight d+2*bayWidth d)
    let k := 4*((δ+16)/8)+1
    let a := δ/2-8
    44≤δ ∧ (2^k+1)*2^(bayWidth d-bayHeight d)≤2^k*(2^bayWidth d-d) ∧
    2^a*(2^bayWidth d-d)<(2^(a+1)-1)*2^(bayWidth d-bayHeight d) := by
  intro δ k a
  have gap := ole_width D free bad upper
  obtain ⟨m,t,f,x,q,H⟩ := endive_data D free bad upper
  have fail : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,bad⟩
  have grade := H.grade
  have sc := H.scale
  have off := H.offset
  unfold elmDistance at sc off
  refine ⟨by unfold δ; omega,(mlv_width D free bad upper).2,?_⟩
  rw [show a=t-11 by unfold a δ;omega]
  exact pav_cut fail H (by omega)

#print axioms pav_phase_check
#print axioms pav_phase
#print axioms pav_check
#print axioms pav_ok
#print axioms pav_path
#print axioms pav_cut
#print axioms pav_strong
#print axioms pav_width

end FiveSeedForest
