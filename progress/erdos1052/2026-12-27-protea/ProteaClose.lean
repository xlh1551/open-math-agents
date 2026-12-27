import ProteaCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H K L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def PrtClose (U e : ℕ) : Prop :=
  ∃ p r d : ℕ, p.Prime ∧ r.Prime ∧ p<r ∧ e=p*r ∧ PoppyBad e d ∧
    elmDistance e (2*bayWidth d)≤U ∧
    (elmDistance e (2*bayWidth d)+(r-p)≤2*U ∨ (2*bayWidth d≤e ∧ r-p≤2*U))

theorem prt_contains (hit : OncClose U e) : PrtClose U e := by
  obtain ⟨p,r,pp,rp,near,fac,gap,d,bad,le⟩ := hit
  exact ⟨p,r,d,pp,rp,near,fac,bad,le,Or.inl (by omega)⟩

theorem prt_close (U : ℕ) (lo : 8≤U) :
    ∃ F : Finset ℕ, F.card≤(2^31+96*(U+1)*(2*U+1))*2^((25*U+45)/46) ∧
      ∀ e, e∈F ↔ PrtClose U e := by
  let K := (25*U+45)/46
  let A := 2*U-K
  have budget : 3*K+4≤2*A := by unfold A K;omega
  have ub : U≤2*K := by unfold K;omega
  have eq : A+K=2*U := by unfold A K;omega
  have cap : (5*((2*A+U-12)/2)+17)/18≤K := by unfold A K;omega
  refine ⟨(oncSet (2*A) U ∪ prtTail A K U).filter (PrtClose U),?_,?_⟩
  · apply (card_filter_le _ _).trans
    apply (card_union_le _ _).trans
    rw [add_mul]
    apply Nat.add_le_add
    · rw [←pow_add]
      exact (onc_card _ _).trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left cap 31))
    have tail := prt_tail_card A K U
    rw [eq] at tail
    exact tail
  intro e
  rw [mem_filter]
  refine ⟨And.right,fun hit => ⟨?_,hit⟩⟩
  obtain ⟨p,r,d,pp,rp,near,fac,bad,le,win⟩ := hit
  by_cases large : 2^A≤p
  · exact mem_union_right _ (prt_mem bad pp rp fac near budget large le ub (by rw [eq];exact win))
  have h := prt_small_log budget pp rp fac (lt_of_not_ge large) (by omega)
  exact mem_union_left _ (onc_mem.mpr ⟨h,d,bad,le⟩)

theorem prt_close_256 :
    ∃ F : Finset ℕ, F.card≤2^172 ∧ ∀ e, e∈F ↔ PrtClose 256 e := by
  obtain ⟨F,card,ok⟩ := prt_close 256 (by decide)
  exact ⟨F,card.trans (by decide),ok⟩

#print axioms prt_contains
#print axioms prt_close
#print axioms prt_close_256

end FiveSeedForest
