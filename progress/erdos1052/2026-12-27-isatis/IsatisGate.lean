import IsatisPhase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def istQ (F : ℕ) : ℕ := F+1+F%2

def istMask (r : ℕ) : ℕ :=
  if r=0 then 475368975085586025561263702400
  else if r=1 then 664613999749375078929698246956679169
  else if r=2 then 6442450950
  else 664613997892457936452325742605631489

def istReady (m F : ℕ) : Bool :=
  (istMask (m%4)/2^(F%120))%2 == 1

theorem ist_masks : ∀ z : Fin 120, ∀ k : Fin 4, ∀ v : Fin 3,
    istQ z.val%120=istPhase k.val (2*v.val+1) →
    (istMask k.val/2^z.val)%2=1 := by decide +kernel

theorem ist_ready (H : IstData e d j h u m q) (eq : istQ F=q) :
    istReady m F=true := by
  have rel : istQ (F%120)%120=istQ F%120 := by unfold istQ;omega
  have chosen : ∃ v : Fin 3, 2*v.val+1=istRep u := by
    unfold istRep
    split_ifs
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    exact ⟨2,rfl⟩
  obtain ⟨v,hv⟩ := chosen
  rw [istReady,beq_iff_eq]
  apply ist_masks ⟨F%120,by omega⟩ ⟨m%4,by omega⟩ v
  simp only [rel,eq,hv]
  exact ist_phase H

theorem ist_gate (H : IstData e d j h u m q) (pref : p=jsnTop d j h m) :
    istReady m (p^2/2^(m+2))=true ∧ istQ (p^2/2^(m+2))=q ∧ 2^(m+2)*(q-1)<(p+1)^2 := by
  have fit := H.fit
  have deep := H.deep
  obtain ⟨lo,hi⟩ := jsn_band H.band (k:=m) (by omega) fit le_rfl (by omega)
    pref (n:=q-1) (by simp)
  have cap : p<2^(m+1) := by
    rw [pref,jsnTop,Nat.div_lt_iff_lt_mul (by positivity),pow_succ',mul_assoc,
      ←pow_add,Nat.add_sub_of_le fit]
    exact H.band.high
  have eq : istQ (p^2/2^(m+2))=q := by
    have := ist_q_odd H
    unfold istQ
    rcases ole_close cap lo hi with h|h <;> omega
  exact ⟨ist_ready H eq,eq,hi⟩

#print axioms ist_masks
#print axioms ist_ready
#print axioms ist_gate

end FiveSeedForest
