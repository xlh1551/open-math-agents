import XeranthemumSize

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {S : Finset ℕ}

def XerPieces (x L p : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a v : ℕ, a+v≤L → (∀ i∈S, i≤a ∨ a+v ≤ i) →
    ∃q : ℕ, 0<q ∧ q≤p ∧ CrocusPeriodic x a v q

theorem xer_pieces (bad : PoppyBad e d) (room : XerRoom e d p)
    (which : x=2^bayWidth d-d ∨ x=d-1 ∨ x=d)
    (pieces : XerPieces x (bayWidth d-bayHeight d) p S) :
    XerMarked (bayWidth d-bayHeight d) (xerSpan e d p) S := by
  intro a v stop skip
  obtain ⟨q,pos,cap,per⟩ := pieces a v stop (by
    intro i hi
    have := skip i hi
    omega)
  exact xer_mono (xer_period bad (p:=q) (by unfold XerRoom at *;omega) which stop pos per) (by unfold xerSpan;omega)

def xerMismatch (x L p : ℕ) : Finset ℕ :=
  (range (L-p)).filter (fun i => x.testBit i ≠ x.testBit (i+p))

theorem xer_mismatch (bad : PoppyBad e d) (room : XerRoom e d p)
    (which : x=2^bayWidth d-d ∨ x=d-1 ∨ x=d) (pos : 0<p)
    (len : L=bayWidth d-bayHeight d) :
    XerMarked L (xerSpan e d p) (xerMismatch x L p) := by
  intro a v stop skip
  rw [len] at stop ⊢
  apply xer_period bad room which stop pos
  intro t lt
  by_contra no
  have mem : a+t∈xerMismatch x L p :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),no⟩
  have := skip _ mem
  omega

def xerErrors (x L : ℕ) (pattern : ℕ → Bool) : Finset ℕ :=
  (range L).filter (fun i => x.testBit i ≠ pattern i)

theorem xer_errors (bad : PoppyBad e d) (room : XerRoom e d p)
    (which : x=2^bayWidth d-d ∨ x=d-1 ∨ x=d) (pos : 0<p)
    (len : L=bayWidth d-bayHeight d) (pattern : ℕ → Bool)
    (per : ∀ i : ℕ,i+p<L → pattern i=pattern (i+p)) :
    XerMarked L (xerSpan e d p) (xerErrors x L pattern) := by
  intro a v stop skip
  have agree (i : ℕ) (lo : a ≤ i) (hi : i<a+v) : x.testBit i=pattern i := by
    by_contra no
    have mem : i∈xerErrors x L pattern :=
      mem_filter.mpr ⟨mem_range.mpr (by omega),no⟩
    have := skip _ mem
    omega
  rw [len] at stop ⊢
  apply xer_period bad room which stop pos
  intro t lt
  rw [agree (a+t) (by omega) (by omega),agree (a+t+p) (by omega) (by omega)]
  exact per _ (by omega)

#print axioms xer_pieces
#print axioms xer_mismatch
#print axioms xer_errors

end FiveSeedForest
