import TracheliumWitness
import TracheliumWindows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

attribute [local irreducible] mhnPrior_quillAll tclZeros tclAll

noncomputable def tclJoint (R T U V k : ℕ) (W : Finset ℕ) (A K X Y : ℕ) :=
  (rdkJoint R T U V k W A K ∪ tclZeros R U (X+Y)) ∪
    (tclAll X Y U).image (fun e => e%2^R)

theorem tcl_subset (R T U V k : ℕ) (W : Finset ℕ) (A K X Y : ℕ) :
    tclJoint R T U V k W A K X Y ⊆ range (2^R) := by
  apply union_subset (union_subset (rdk_subset R T U V k W A K) (tcl_zeros_subset R U (X+Y)))
  intro x hit
  obtain ⟨e,_,rfl⟩ := mem_image.mp hit
  exact mem_range.mpr (Nat.mod_lt _ (by positivity))

theorem tcl_joint_card {W : Finset ℕ}
    (h : TClBudget R T U G X Y f)
    (cap : (5*((T+U-12)/2)+17)/18+1≤f)
    (prime : (ndnExceptions R V k).card≤2^(22+f)) (sq : W.card≤2^(13+f))
    (width : U≤2*R) (span : A+K≤4*R) (room : K+2*(R/26)≤f) (pos : 1≤A) (kl : K≤R) :
    (tclJoint R T U V k W A K X Y).card≤2^(31+f) := by
  have zeros := (tcl_zeros_card R U (X+Y)).trans (tcl_zero_budget h)
  have extra := (tcl_all_card X Y U).trans (tcl_pos_budget h)
  unfold tclJoint rdkJoint
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (rdk_prior_card cap prime sq width span room pos)
      (card_image_le.trans (rdk_tail_budget A width kl room)))) zeros)) (card_image_le.trans extra)).trans
  rw [pow_add,pow_add,pow_add,pow_add,←add_mul,←add_mul,←add_mul]
  exact Nat.mul_le_mul_right _ (by decide)

def TclRange (T U V k G K e j : ℕ) : Prop :=
  RdkRange T U V k G K e j ∨ ∃ m, 3≤m ∧ SldFamily m U G e j

theorem tcl_extends (h : TgtRange T U V k G K e j) : TclRange T U V k G K e j := by
  rcases h with (old|⟨i,_,off⟩)|⟨i,_,off⟩
  · exact Or.inl old
  · exact Or.inr ⟨3+2*i,by omega,off⟩
  exact Or.inr ⟨4+2*i,by omega,off⟩

theorem tcl_all_range (ml : 1≤m) (off : SldFamily m U G e j) : TclRange T U V k G K e j := by
  by_cases few : m≤31
  · exact tcl_extends (tgt_all_range ml few off)
  exact Or.inr ⟨m,by omega,off⟩

#print axioms tcl_subset
#print axioms tcl_joint_card
#print axioms tcl_extends
#print axioms tcl_all_range

end FiveSeedForest
