import XeranthemumLog

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def XerCount (e d p r : ℕ) : Prop :=
  e^2<288*2^r*(xerSpan e d p)^2 ∧
    (p≤Nat.log 2 e → Nat.log 2 e≤r+Nat.log 2 (e+4-4*bayHeight d)+7 ∧ 10≤r)

theorem xer_ten (hi : 19≤s) (gp : 3≤g) (gcap : g≤s-12)
    (lim : s≤r+Nat.log 2 g+7) : 10≤r := by
  have room : ∀t : ℕ,19≤t → t-12<2^(t-16) := by
    intro t lo
    induction t, lo using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [show n+1-16=n-16+1 by omega,pow_succ]
      omega
  have := Nat.log_lt_of_lt_pow (by omega : g≠0) (gcap.trans_lt (room _ hi))
  omega

theorem xer_count {S : Finset ℕ} (bad : PoppyBad e d)
    (marked : XerRoom e d p → XerMarked (bayWidth d-bayHeight d) (xerSpan e d p) S) :
    XerCount e d p S.card := by
  obtain ⟨n,F,data,free,rfl,fail⟩ := bad
  let E := padicValNat 2 n
  have big : 524599≤E := by
    by_contra! small
    exact (Nat.not_le.mpr fail) (jasmine_pointwise data free small)
  obtain ⟨_,_,quad,gap,late,_⟩ := (iris_candidate data free).resolve_left (Nat.not_le.mpr fail)
  have near := late (by change 524288≤E;omega)
  have lg := crocus_log_le big
  have high := fern_candidate data free
  have gp : 3≤E+4-4*bayHeight d := by unfold E;omega
  have length : E≤4*(bayWidth d-bayHeight d)+2*elmDistance E (2*bayWidth d)+1 := by
    unfold E elmDistance
    omega
  have bound := xer_scale (H:=xerSpan E d p) near lg length rfl marked
  refine ⟨bound,fun small => ?_⟩
  have cap := xer_span big rfl gp near quad (H:=xerSpan E d p) rfl small
  have log := xer_log big bound cap
  exact ⟨log,xer_ten (Nat.le_log_of_pow_le (by decide) (by change 2^19≤E;omega)) gp gap log⟩

#print axioms xer_ten
#print axioms xer_count

end FiveSeedForest
