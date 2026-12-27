import SolidagoMany

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def SldClose (U e : ℕ) : Prop :=
  RdkClose U e ∨ ∃ d, PoppyBad e d ∧ SldMany U (2*U) e (bayWidth d)

theorem sld_contains (h : RdkClose U e) : SldClose U e := Or.inl h

theorem sld_cover (hit : SldClose U e) (base : 7≤A) (budget : 3*K+4≤2*A)
    (ub : U≤2*K) (eq : A+K=2*U) (kdef : K=(25*U+45)/46) :
    e∈(oncSet (2*A+4) U ∪ (prtTail A K U ∪ qsnTail A K U)) ∪
      (rdkTail A K U ∪ sldMany A K U) := by
  simp only [mem_union]
  rcases hit with old|⟨d,bad,off⟩
  · have h := rdk_cover old base budget ub eq kdef
    simp only [mem_union] at h
    rcases h with ((rect|tail)|below)
    · obtain ⟨small,h⟩ := onc_mem.mp rect
      exact Or.inl (Or.inl (onc_mem.mpr ⟨by omega,h⟩))
    · exact Or.inl (Or.inr tail)
    exact Or.inr (Or.inl below)
  rcases sld_many (A:=A) (K:=K) bad off base (by omega) ub eq.ge with small|tail
  · obtain ⟨i,hi,h⟩ := off
    exact Or.inl (Or.inl (onc_mem.mpr ⟨small,d,bad,h.1⟩))
  exact Or.inr (Or.inr tail)

theorem sld_close_sharp (U : ℕ) (lo : 8≤U) :
    let K := (25*U+45)/46
    let A := 2*U-K
    ∃ F : Finset ℕ, F.card≤2^(31+(5*((2*A+4+U-12)/2)+17)/18)+
      1819*(U+1)*(2*U+1)*2^K ∧ ∀ e, e∈F ↔ SldClose U e := by
  intro K A
  have base : 7≤A := by unfold A K;omega
  have budget : 3*K+4≤2*A := by unfold A K;omega
  have ub : U≤2*K := by unfold K;omega
  have eq : A+K=2*U := by unfold A K;omega
  have rect := onc_card (2*A+4) U
  have below := (rdk_tail_card A K U).trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (show K+1≤2*U+1 by omega)))
  refine ⟨((oncSet (2*A+4) U ∪ (prtTail A K U ∪ qsnTail A K U)) ∪
    (rdkTail A K U ∪ sldMany A K U)).filter (SldClose U),?_,?_⟩
  · apply (card_filter_le _ _).trans
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add rect ((card_union_le _ _).trans
        (Nat.add_le_add (prt_tail_card A K U) (qsn_tail_card A K U)))))
      ((card_union_le _ _).trans (Nat.add_le_add below (sld_many_card A K U)))).trans
    rw [eq]
    exact le_of_eq (by ring)
  intro e
  rw [mem_filter]
  exact ⟨And.right,fun hit => ⟨sld_cover hit base budget ub eq rfl,hit⟩⟩

theorem sld_close (U : ℕ) (lo : 8≤U) :
    ∃ F : Finset ℕ, F.card≤(2^31+1819*(U+1)*(2*U+1))*2^((25*U+45)/46) ∧
      ∀ e, e∈F ↔ SldClose U e := by
  obtain ⟨F,card,ok⟩ := sld_close_sharp U lo
  refine ⟨F,card.trans ?_,ok⟩
  rw [add_mul,←pow_add]
  exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (by omega)) _

theorem sld_close_256 :
    ∃ F : Finset ℕ, F.card≤2^170 ∧ ∀ e, e∈F ↔ SldClose 256 e := by
  obtain ⟨F,card,ok⟩ := sld_close_sharp 256 (by decide)
  exact ⟨F,card.trans (by decide),ok⟩

#print axioms sld_contains
#print axioms sld_cover
#print axioms sld_close_sharp
#print axioms sld_close
#print axioms sld_close_256

end FiveSeedForest
