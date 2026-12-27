import OncidiumProducts

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def OncClose (U e : ℕ) : Prop :=
  ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p<r ∧ e=p*r ∧ r-p≤U ∧
    ∃ d, PoppyBad e d ∧ elmDistance e (2*bayWidth d)≤U

def OncLower (U e : ℕ) : Prop :=
  ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p<r ∧ e=p*r ∧ 3*(r-p)≤U ∧
    ∃ d, PoppyBad e d ∧ 2*bayWidth d≤e ∧ elmDistance e (2*bayWidth d)≤U

theorem onc_close (U : ℕ) (lo : 4≤U) :
    ∃ F : Finset ℕ, F.card≤2^(30+(25*U+35)/36) ∧ ∀ e, e∈F ↔ OncClose U e := by
  refine ⟨(oncSet (4*U) U).filter (OncClose U),?_,?_⟩
  · apply (card_filter_le _ _).trans
    apply (onc_card _ _).trans
    exact Nat.pow_le_pow_right (by decide) (by omega)
  intro e
  rw [mem_filter]
  refine ⟨And.right,fun hit => ⟨onc_mem.mpr ?_,hit⟩⟩
  obtain ⟨p,r,pp,rp,near,fac,gap,d,bad,win⟩ := hit
  exact ⟨onc_product_log bad pp rp fac near gap win,d,bad,win⟩

theorem onc_lower (U : ℕ) (lo : 4≤U) :
    ∃ F : Finset ℕ, F.card≤2^(30+(5*U+11)/12) ∧ ∀ e, e∈F ↔ OncLower U e := by
  refine ⟨(oncSet (2*U) U).filter (OncLower U),?_,?_⟩
  · apply (card_filter_le _ _).trans
    apply (onc_card _ _).trans
    exact Nat.pow_le_pow_right (by decide) (by omega)
  intro e
  rw [mem_filter]
  refine ⟨And.right,fun hit => ⟨onc_mem.mpr ?_,hit⟩⟩
  obtain ⟨p,r,pp,rp,near,fac,gap,d,bad,side,win⟩ := hit
  exact ⟨onc_lower_log bad pp rp fac near gap side win,d,bad,win⟩

#print axioms onc_close
#print axioms onc_lower

end FiveSeedForest
