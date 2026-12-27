import ProteaClose

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H K L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

attribute [local irreducible] mhnPrior_quillAll

theorem prt_prior_card {W : Finset ℕ}
    (cap : (5*((T+U-12)/2)+17)/18+1≤f)
    (prime : (ndnExceptions R V k).card≤2^(22+f)) (sq : W.card≤2^(13+f)) :
    (oncJoint R T U V k W).card≤(2^30+(2^22+2^13))*2^f := by
  have first : (oncSet T U).card≤2^(30+f) :=
    (onc_card T U).trans (Nat.pow_le_pow_right (by decide) (by omega))
  unfold oncJoint
  apply (card_le_card inter_subset_left).trans
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (card_image_le.trans first)
    ((card_union_le _ _).trans (Nat.add_le_add prime (card_image_le.trans sq)))).trans
  rw [pow_add,pow_add,pow_add,←add_mul,←add_mul]

theorem prt_linear (R : ℕ) : R+1≤2^(5+R/26) := by
  rw [pow_add]
  have := Nat.lt_two_pow_self (n:=R/26)
  omega

theorem prt_tail_budget (width : U≤2*R) (span : A+K≤4*R)
    (room : K+2*(R/26)≤f) : (prtTail A K U).card≤2^(20+f) := by
  have linear := prt_linear R
  apply (prt_tail_card _ _ _).trans
  calc
    _ ≤ 96*(2*2^(5+R/26))*(4*2^(5+R/26))*2^K :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))
    _ = (96*8)*(2^(5+R/26)*2^(5+R/26)*2^K) := by ring
    _ ≤ 2^10*(2^(5+R/26)*2^(5+R/26)*2^K) := Nat.mul_le_mul_right _ (by decide)
    _ ≤ 2^(20+f) := by
      rw [←pow_add,←pow_add,←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

noncomputable def prtJoint (R T U V k : ℕ) (W : Finset ℕ) (A K : ℕ) :=
  oncJoint R T U V k W ∪ (prtTail A K U).image (fun e => e%2^R)

theorem prt_subset (R T U V k : ℕ) (W : Finset ℕ) (A K : ℕ) :
    prtJoint R T U V k W A K ⊆ range (2^R) := by
  apply union_subset (onc_subset R T U V k W)
  intro x hit
  obtain ⟨e,_,rfl⟩ := mem_image.mp hit
  exact mem_range.mpr (Nat.mod_lt _ (by positivity))

theorem prt_joint_card {W : Finset ℕ}
    (cap : (5*((T+U-12)/2)+17)/18+1≤f)
    (prime : (ndnExceptions R V k).card≤2^(22+f)) (sq : W.card≤2^(13+f))
    (width : U≤2*R) (span : A+K≤4*R) (room : K+2*(R/26)≤f) :
    (prtJoint R T U V k W A K).card≤2^(31+f) := by
  unfold prtJoint
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (prt_prior_card cap prime sq)
    (card_image_le.trans (prt_tail_budget width span room))).trans
  rw [pow_add,pow_add,←add_mul]
  exact Nat.mul_le_mul_right _ (by decide)

#print axioms prt_prior_card
#print axioms prt_linear
#print axioms prt_tail_budget
#print axioms prt_subset
#print axioms prt_joint_card

end FiveSeedForest
