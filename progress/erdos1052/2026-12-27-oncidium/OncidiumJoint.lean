import OncidiumClose

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

attribute [local irreducible] mhnPrior_quillAll

def OncRange (T U V k e j : ℕ) : Prop :=
  (Nat.log 2 e≤T ∧ elmDistance e (2*j)≤U) ∨
  (e.Prime ∧ e-2*j≤max V (Nat.log 2 e+k)) ∨
  (elmDistance e (2*j)≤U ∧ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p≤r ∧ e=p*r ∧ r-p≤U)

noncomputable def oncJoint (R T U V k : ℕ) (W : Finset ℕ) :=
  ((oncSet T U).image (fun e => e%2^R) ∪
    (ndnExceptions R V k ∪ W.image (fun p => p^2%2^R))) ∩ range (2^R)

theorem onc_subset (R T U V k : ℕ) (W : Finset ℕ) : oncJoint R T U V k W ⊆ range (2^R) :=
  inter_subset_right

theorem onc_joint_card {W : Finset ℕ}
    (cap : (5*((T+U-12)/2)+17)/18+1≤f)
    (prime : (ndnExceptions R V k).card≤2^(22+f)) (sq : W.card≤2^(13+f)) :
    (oncJoint R T U V k W).card≤2^(31+f) := by
  have first : (oncSet T U).card≤2^(30+f) :=
    (onc_card T U).trans (Nat.pow_le_pow_right (by decide) (by omega))
  unfold oncJoint
  apply (card_le_card inter_subset_left).trans
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (card_image_le.trans first)
    ((card_union_le _ _).trans (Nat.add_le_add prime (card_image_le.trans sq)))).trans
  rw [pow_add,pow_add,pow_add,pow_add,←add_mul,←add_mul]
  exact Nat.mul_le_mul_right _ (by decide)

theorem onc_height {S W : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pos : 1≤R) (size : 4*U≤T) (wide : 2*R≤V)
    (sq : ∀ p : ℕ, p.Prime → padicValNat 2 n=p^2 →
      elmDistance (padicValNat 2 n) (2*bayWidth d)≤U → p%2^R∉W →
      4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15)
    (win : OncRange T U V k (padicValNat 2 n) (bayWidth d))
    (clear : padicValNat 2 n%2^R∉oncJoint R T U V k W) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! bad
  have fail : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,bad⟩
  have small : padicValNat 2 n%2^R ∈ range (2^R) :=
    mem_range.mpr (Nat.mod_lt _ (by positivity))
  have outside := fun h => clear (mem_inter.mpr ⟨h,small⟩)
  have block (st : Nat.log 2 (padicValNat 2 n)≤T)
      (le : elmDistance (padicValNat 2 n) (2*bayWidth d)≤U) : False := by
    have hit : padicValNat 2 n∈oncSet T U := onc_mem.mpr ⟨st,d,fail,le⟩
    exact outside (mem_union_left _ (mem_image_of_mem _ hit))
  rcases win with ⟨st,le⟩|⟨ep,le⟩|⟨le,p,r,pp,rp,near,fac,gap⟩
  · exact block st le
  · exact bad.not_ge (ndn_height D free ep pos wide le
      (fun h => outside (mem_union_right _ (mem_union_left _ h))))
  rcases near.eq_or_lt with same|lt
  · subst r
    rw [←pow_two] at fac
    apply bad.not_ge
    apply sq p pp fac le
    intro hit
    apply outside
    refine mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨_,hit,?_⟩))
    rw [fac]
    exact (Nat.pow_mod p 2 (2^R)).symm
  exact block ((onc_product_log fail pp rp fac lt gap le).trans size) le

#print axioms onc_subset
#print axioms onc_joint_card
#print axioms onc_height

end FiveSeedForest
