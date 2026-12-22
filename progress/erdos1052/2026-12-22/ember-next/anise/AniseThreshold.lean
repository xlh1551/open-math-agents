import AniseOriginal

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def aniseMax (Z : ℕ → ℕ) (N : ℕ) := (Icc 1 N).sup Z

theorem anise_max_small (Z : ℕ → ℕ)
    (small : ∀ c : ℕ,∃ B,∀ N≥B,c*Z N≤Nat.log 2 N) (c : ℕ) :
    ∃ B,∀ N≥B,c*aniseMax Z N≤Nat.log 2 N := by
  obtain ⟨A,le⟩ := small c
  refine ⟨max 1 (2^(c*aniseMax Z A)),fun N hn => ?_⟩
  obtain ⟨np,big⟩ := max_le_iff.mp hn
  obtain ⟨e,he,eq⟩ := exists_mem_eq_sup (Icc 1 N)
    ⟨1,mem_Icc.mpr ⟨le_rfl,np⟩⟩ Z
  obtain ⟨ep,hi⟩ := mem_Icc.mp he
  unfold aniseMax
  rw [eq]
  rcases le_or_gt A e with h|h
  · exact (le e h).trans (Nat.log_mono_right hi)
  have cap : Z e≤aniseMax Z A := le_sup (mem_Icc.mpr ⟨ep,h.le⟩)
  exact (Nat.mul_le_mul_left c cap).trans
    ((Nat.le_log_iff_pow_le (by decide : 1<2) (by omega : N≠0)).mpr big)

open FiveNoFive FiveSuccessorCatalog

theorem anise_varying (Z : ℕ → ℕ)
    (small : ∀ c : ℕ,∃ B,∀ N≥B,c*Z N≤Nat.log 2 N) (k : ℕ) :
    ∃ B,∀ N≥B,∃ E : Finset ℕ,E⊆Icc 1 N ∧ k*E.card≤Nat.count Nat.Prime (N+1) ∧
      ∀ {n d : ℕ} {S : Finset ℕ},Data n S → CamelliaFree n S d →
        let e := padicValNat 2 n
        e≤N → e∉E → 4*bayHeight d+Z e<e+4 := by
  obtain ⟨B,le⟩ := anise_original (aniseMax Z) (anise_max_small Z small) k
  refine ⟨B,fun N hn => ?_⟩
  obtain ⟨E,sub,size,good⟩ := le N hn
  refine ⟨E,sub,size,?_⟩
  intro n d S data free e hi outside
  have res : e%6=1 := data.residue
  have cap : Z e≤aniseMax Z N := le_sup (mem_Icc.mpr ⟨by omega,hi⟩)
  exact lt_of_le_of_lt (Nat.add_le_add_left cap _) (good data free hi outside)

#print axioms anise_max_small
#print axioms anise_varying

end FiveSeedForest
