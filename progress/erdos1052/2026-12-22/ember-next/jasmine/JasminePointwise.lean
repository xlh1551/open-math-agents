import JasmineExamples

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem jasmine_pointwise {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (small : padicValNat 2 n<524599) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! bad
  let e := padicValNat 2 n
  let h := bayHeight d
  have low : 524288≤e := cassia_failure D free bad
  change e<524599 at small
  have hp : h.Prime := (camellia_leaf D free).2.1
  have nd (p : ℕ) (dp : p∣h) (lp : 1<p) (sp : p<h) : False := by
    have := hp.eq_one_or_self_of_dvd p dp
    omega
  rcases jasmine_frontier D free bad (by omega) with ⟨edge,phase,_⟩|⟨seven,phase,_⟩
  · change e+1=4*h at edge
    change e%240=163 ∨ e%240=211 at phase
    have opts : h=131081 ∨ h=131093 ∨ h=131141 := by
      have v : e/240=2184 ∨ e/240=2185 := by omega
      rcases v with z|z <;> omega
    rcases opts with z|z|z
    · exact nd 19 (by omega) (by decide) (by omega)
    · exact nd 337 (by omega) (by decide) (by omega)
    exact nd 199 (by omega) (by decide) (by omega)
  change e=4*h+3 at seven
  change e%48=7 at phase
  have opts : e=524311 ∨ e=524359 ∨ e=524407 ∨ e=524455 ∨ e=524503 ∨ e=524551 := by
    have up : e/48≤10929 := by omega
    have dn : 10922≤e/48 := by omega
    interval_cases e/48 <;> omega
  rcases opts with z|z|z|z|z|z
  · exact nd 23 (by omega) (by decide) (by omega)
  · exact nd 7 (by omega) (by decide) (by omega)
  · exact cassia_index_residue D (show 29∣e by omega) (by decide)
  · exact cassia_index_residue D (show 5∣e by omega) (by decide)
  · exact nd 5 (by omega) (by decide) (by omega)
  exact nd 71 (by omega) (by decide) (by omega)

#print axioms jasmine_pointwise

end FiveSeedForest
