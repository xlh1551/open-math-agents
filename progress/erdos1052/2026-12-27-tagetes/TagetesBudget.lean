import TagetesCover

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

attribute [local irreducible] mhnPrior_quillAll

theorem tgt_tail_budget (width : U≤2*R) (span : A+K≤4*R)
    (room : K+2*(R/26)≤f+2) : (tgtMany A K U).card≤2^(28+f) := by
  have linear := prt_linear R
  apply (tgt_many_card _ _ _).trans
  calc
    _ ≤ 4760*(2*2^(5+R/26))*(4*2^(5+R/26))*2^K :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))
    _ = (4760*8)*(2^(5+R/26)*2^(5+R/26)*2^K) := by ring
    _ ≤ 2^16*(2^(5+R/26)*2^(5+R/26)*2^K) := Nat.mul_le_mul_right _ (by decide)
    _ ≤ 2^(28+f) := by
      rw [←pow_add,←pow_add,←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

noncomputable def tgtJoint (R T U V k : ℕ) (W : Finset ℕ) (A K : ℕ) :=
  sldJoint R T U V k W A K ∪ (tgtMany (A-2) (K+2) U).image (fun e => e%2^R)

theorem tgt_subset (R T U V k : ℕ) (W : Finset ℕ) (A K : ℕ) :
    tgtJoint R T U V k W A K ⊆ range (2^R) := by
  apply union_subset (sld_subset R T U V k W A K)
  intro x hit
  obtain ⟨e,_,rfl⟩ := mem_image.mp hit
  exact mem_range.mpr (Nat.mod_lt _ (by positivity))

theorem tgt_joint_card {W : Finset ℕ}
    (cap : (5*((T+U-12)/2)+17)/18+1≤f)
    (prime : (ndnExceptions R V k).card≤2^(22+f)) (sq : W.card≤2^(13+f))
    (width : U≤2*R) (span : A+K≤4*R) (room : K+2*(R/26)≤f) (pos : 9≤A) (kl : K≤R) :
    (tgtJoint R T U V k W A K).card≤2^(31+f) := by
  have tail := tgt_tail_budget (A:=A-2) (K:=K+2) (f:=f) width (by omega) (by omega)
  have off := sld_tail_budget (A:=A-2) (K:=K+2) (f:=f) width (by omega) (by omega)
  unfold tgtJoint sldJoint rdkJoint
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (rdk_prior_card cap prime sq width span room (by omega))
      (card_image_le.trans (rdk_tail_budget A width kl room)))) (card_image_le.trans off))) (card_image_le.trans tail)).trans
  rw [pow_add,pow_add,pow_add,pow_add,←add_mul,←add_mul,←add_mul]
  exact Nat.mul_le_mul_right _ (by decide)

#print axioms tgt_tail_budget
#print axioms tgt_subset
#print axioms tgt_joint_card

end FiveSeedForest
