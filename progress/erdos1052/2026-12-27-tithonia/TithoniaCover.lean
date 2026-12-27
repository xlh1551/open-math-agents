import TithoniaWitness

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

attribute [local irreducible] tthAll oncSet prtTail qsnTail rdkTail

def TthClose (e : ℕ) : Prop :=
  RdkClose 256 e ∨ ∃ d m, PoppyBad e d ∧ 3≤m ∧ SldFamily m 256 512 e (bayWidth d)

theorem tth_contains (h : TgtClose 256 e) : TthClose e := by
  rcases h with (old|⟨d,bad,i,_,off⟩)|⟨d,bad,i,_,off⟩
  · exact Or.inl old
  · exact Or.inr ⟨d,3+2*i,bad,by omega,off⟩
  exact Or.inr ⟨d,4+2*i,bad,by omega,off⟩

theorem tth_cover (hit : TthClose e) :
    e∈((oncSet 749 256 ∪ (prtTail 372 140 256 ∪ qsnTail 372 140 256)) ∪
      rdkTail 372 140 256) ∪ tthAll := by
  simp only [mem_union]
  rcases hit with old|⟨d,m,bad,ml,le,p,r,g,pp,rp,fac,gap,gp,win⟩
  · have h := rdk_cover (U:=256) (e:=e) (A:=372) (K:=140) old (by decide) (by decide) (by decide) rfl rfl
    simp only [mem_union] at h
    rcases h with ((rect|tail)|below)
    · obtain ⟨small,h⟩ := onc_mem.mp rect
      exact Or.inl (Or.inl (Or.inl (onc_mem.mpr ⟨by omega,h⟩)))
    · exact Or.inl (Or.inl (Or.inr tail))
    exact Or.inl (Or.inr below)
  have mh : m≤512 := by omega
  by_cases large : 2^370≤p
  · exact Or.inr (tth_all_mem (e:=e) (m:=m) ml mh (tth_mem (e:=e) (d:=d) bad pp rp fac ml mh gap gp large le win))
  have small := sld_small_log (K:=142) (b:=10) (by decide : 142≤370)
    pp rp fac (lt_of_not_ge large) ml (by omega) gap (by omega)
  exact Or.inl (Or.inl (Or.inl (onc_mem.mpr ⟨small,d,bad,le⟩)))

theorem tth_budget :
    2^169+(320*257*513+224*257*141)*2^140+1643475*tthQ≤2^170 := by decide +kernel

theorem tth_close_256 :
    ∃ F : Finset ℕ, F.card≤2^170 ∧ ∀ e, e∈F ↔ TthClose e := by
  refine ⟨(((oncSet 749 256 ∪ (prtTail 372 140 256 ∪ qsnTail 372 140 256)) ∪
    rdkTail 372 140 256) ∪ tthAll).filter TthClose,?_,?_⟩
  · apply (card_filter_le _ _).trans
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (onc_card 749 256)
        ((card_union_le _ _).trans (Nat.add_le_add (prt_tail_card 372 140 256)
          (qsn_tail_card 372 140 256))))) (rdk_tail_card 372 140 256))) tth_all_card).trans
    exact tth_budget
  intro e
  rw [mem_filter]
  exact ⟨And.right,fun hit => ⟨tth_cover (e:=e) hit,hit⟩⟩

#print axioms tth_contains
#print axioms tth_cover
#print axioms tth_budget
#print axioms tth_close_256

end FiveSeedForest
