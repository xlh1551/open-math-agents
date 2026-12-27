import RudbeckiaCover

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H K L M P N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

attribute [local irreducible] mhnPrior_quillAll

theorem rdk_tail_budget (A : ℕ) (width : U≤2*R) (span : K≤R)
    (room : K+2*(R/26)≤f) : (rdkTail A K U).card≤2^(20+f) := by
  have linear := prt_linear R
  apply (rdk_tail_card _ _ _).trans
  calc
    _ ≤ 224*(2*2^(5+R/26))*2^(5+R/26)*2^K :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))
    _ = (224*2)*(2^(5+R/26)*2^(5+R/26)*2^K) := by ring
    _ ≤ 2^10*(2^(5+R/26)*2^(5+R/26)*2^K) := Nat.mul_le_mul_right _ (by decide)
    _ ≤ 2^(20+f) := by
      rw [←pow_add,←pow_add,←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

noncomputable def rdkJoint (R T U V k : ℕ) (W : Finset ℕ) (A K : ℕ) :=
  qsnJoint R T U V k W A K ∪ (rdkTail A K U).image (fun e => e%2^R)

theorem rdk_subset (R T U V k : ℕ) (W : Finset ℕ) (A K : ℕ) :
    rdkJoint R T U V k W A K ⊆ range (2^R) := by
  apply union_subset (qsn_subset R T U V k W A K)
  intro x hit
  obtain ⟨e,_,rfl⟩ := mem_image.mp hit
  exact mem_range.mpr (Nat.mod_lt _ (by positivity))

theorem rdk_prior_card {W : Finset ℕ}
    (cap : (5*((T+U-12)/2)+17)/18+1≤f)
    (prime : (ndnExceptions R V k).card≤2^(22+f)) (sq : W.card≤2^(13+f))
    (width : U≤2*R) (span : A+K≤4*R) (room : K+2*(R/26)≤f) (pos : 1≤A) :
    (qsnJoint R T U V k W A K).card≤(2^30+(2^22+2^13)+2^20+2^22)*2^f := by
  have tail := qsn_tail_budget (A:=A-1) (K:=K+1) (f:=f) width (by omega) (by omega)
  unfold qsnJoint prtJoint
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add (prt_prior_card cap prime sq)
      (card_image_le.trans (prt_tail_budget width span room)))) (card_image_le.trans tail)).trans
  rw [pow_add,pow_add,←add_mul,←add_mul]

theorem rdk_joint_card {W : Finset ℕ}
    (cap : (5*((T+U-12)/2)+17)/18+1≤f)
    (prime : (ndnExceptions R V k).card≤2^(22+f)) (sq : W.card≤2^(13+f))
    (width : U≤2*R) (span : A+K≤4*R) (room : K+2*(R/26)≤f) (pos : 1≤A) (kl : K≤R) :
    (rdkJoint R T U V k W A K).card≤2^(31+f) := by
  unfold rdkJoint
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (rdk_prior_card cap prime sq width span room pos)
    (card_image_le.trans (rdk_tail_budget A width kl room))).trans
  rw [pow_add,pow_add,←add_mul]
  exact Nat.mul_le_mul_right _ (by decide)

#print axioms rdk_tail_budget
#print axioms rdk_subset
#print axioms rdk_prior_card
#print axioms rdk_joint_card

end FiveSeedForest
