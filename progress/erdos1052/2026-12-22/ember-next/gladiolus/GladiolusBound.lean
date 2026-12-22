import GladiolusOrders

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem glad_bound (bad : PoppyBad e d)
    (H : Sweetpea e d (bayWidth d) (bayHeight d) u g m q)
    (hit : 2^n∣d-1) : n+min n u<m := by
  have sp := H.lower.split
  have sc := H.scale
  have gr := H.grade
  have room := H.room
  have oh : bayHeight d%2=1 := by
    obtain ⟨k,S,D,free,_,_⟩ := bad
    exact Nat.odd_iff.mp (camellia_leaf D free).2.2
  have dp := H.lower.big
  by_cases low : g≤u
  · have md : d ≡ 1 [MOD 2^n] := ((Nat.modEq_iff_dvd' dp.le).mpr hit).symm
    have lim := dog_unit bad (by omega) (by omega) md
    omega
  have off := (glad_phase H oh).2.2.1
  rcases lt_or_gt_of_ne off with lt|gt
  · exact glad_low H oh (by omega) lt hit
  have size : m≤bayWidth d := by
    have big := (quill_facts bad).2.2.1
    have fail := (quill_facts bad).2.2.2.2.1
    have lg := (nerine_growth (by omega : 361≤e)).2
    omega
  exact glad_positive H oh (bell_band bad H) gt size hit

theorem glad_lower (bad : PoppyBad e d) (side : 2*bayWidth d≤e) :
    let j := bayWidth d
    let h := bayHeight d
    let u := e-2*j
    let g := e+4-4*h
    let n := padicValNat 2 (d-1)
    ∃ m q, Sweetpea e d j h u g m q ∧ q≠2^u+1 ∧
      n=padicValNat 2 (elmDistance q (2^u+1)) ∧ n+min n u<m := by
  intro j h u g n
  obtain ⟨m,q,H⟩ := sweetpea_data bad side
  have oh : bayHeight d%2=1 := by
    obtain ⟨k,S,D,free,_,_⟩ := bad
    exact Nat.odd_iff.mp (camellia_leaf D free).2.2
  have off := (glad_phase H oh).2.2.1
  have dp := H.lower.big
  have hit : 2^n∣d-1 := (padicValNat_dvd_iff_le (by omega : d-1≠0)).mpr le_rfl
  exact ⟨m,q,H,off,glad_orders H off,glad_bound bad H hit⟩

#print axioms glad_bound
#print axioms glad_lower

end FiveSeedForest
