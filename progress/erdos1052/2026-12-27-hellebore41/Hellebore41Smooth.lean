import Hellebore41Pair

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000

def hlbKs : List ℕ := [
  2, 8, 32, 38, 44, 68, 128, 152, 158, 164, 176, 242, 272, 374, 512, 578,
  608, 632, 656, 704, 722, 836, 902, 968, 1088, 1292, 1394, 1496]

def hlbSieve : List ℕ := [
  5, 7, 13, 23, 29, 31, 37, 43, 47, 53, 59, 61, 67, 71, 73, 83,
  89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
  173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
  263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
  359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449,
  457, 461, 463, 467, 479, 487, 491, 499, 523, 541, 547, 571, 577, 601, 607, 613,
  619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823,
  829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997]

theorem hlb_smooth {k : ℕ} (rem : k%6 = 2) (small : k < 2000)
    (supp : k.primeFactors ⊆ insert 2 (crlLabels 41)) : k ∈ hlbKs := by
  have avoid : ∀ p ∈ hlbSieve, 2 ≤ p ∧ ∀ s ∈ [2,11,17,19,41,79], ¬ s ∣ p := by
    decide +kernel
  have cover : ∀ i ∈ List.range 333, 6*i+2 ∈ hlbKs ∨ ∃ p ∈ hlbSieve, p ∣ 6*i+2 := by
    decide +kernel
  have alt := cover (k/6) (List.mem_range.mpr (by omega))
  rw [show 6*(k/6)+2 = k by omega] at alt
  rcases alt with hit|⟨p, pm, dv⟩
  · exact hit
  obtain ⟨ge, out⟩ := avoid p pm
  obtain ⟨s, pr, sp⟩ := Nat.exists_prime_and_dvd (show p ≠ 1 by omega)
  have sm := supp (Nat.mem_primeFactors.mpr ⟨pr, sp.trans dv, by omega⟩)
  exact False.elim (out s (by simpa [crlLabels] using sm) sp)

/-- Only the listed child keys and 28 smooth multipliers remain. The
price a on parents need only dominate one on the forest. -/
theorem hlb_complete {n : ℕ} {S W : Finset ℕ} {a : ℕ → ℚ}
    (D : Data n S) (shape : S = crlLabels 41) (C : chrClosed n S W)
    (ap : ∀ q ∈ W, 1 ≤ a q)
    (check : ∀ q ∈ hlbKeys, ∀ k ∈ hlbKs, ∀ r ∈ W, r+1 = q*k →
      hlbRet q ≤ a r * hlbY r) :
    (∏ q ∈ arn_terminals W, hlbY q) ≤
      (∏ r ∈ W \ arn_terminals W, a r) * arnRatio W := by
  have pr (q : ℕ) (h : q ∈ W) : 1 < q := (ced_spec D (C.1 h)).1.one_lt
  refine evg_binary (b := hlbBoost) D C
    (fun q h => (hlb_y_pos (pr q h)).le) (fun q h => zero_le_one.trans (ap q h))
    (fun q h => hlb_boost (pr q h)) (fun q h => hlb_cancel (pr q h)) ?_ ?_
  · intro r rm q qm k edge rem supp
    have bound : hlbRet q ≤ a r * hlbY r := by
      by_cases wide : q ∉ hlbKeys ∨ 2000 ≤ k
      · exact (hlb_drop (pr q qm) (by omega) edge.ge wide).trans
          (le_mul_of_one_le_left (hlb_y_pos (pr r rm)).le (ap r rm))
      push Not at wide
      rw [shape] at supp
      exact check q wide.1 k (hlb_smooth rem wide.2 supp) r rm edge
    rw [←hlb_inverse (pr q qm)]
    exact mul_le_mul_of_nonneg_right bound (zero_le_one.trans (hlb_boost (pr q qm)))
  intro r rm q qm p _ lt edge
  exact hlb_pair (ap r rm) (pr r rm) (pr q qm) lt edge

#print axioms hlb_smooth
#print axioms hlb_complete

end FiveSeedForest
