import GoldenrodComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

/-- Exact mode premiums with one common denominator. -/
def gypNum (j : EybMode) (p q r s t : ℕ) : ℕ :=
  match j with
  | .primary => 1000028^p * 1000025^q * 1000025^r * 1000003^s * 1000003^t
  | .secondary => 1000012^p * 1000012^q * 1000009^r * 1000003^s * 1000004^t
  | .tertiary => 1010000^p * 1000015^q * 1000004^r * 1000002^s * 1000010^t

def gypDen (p q r s t : ℕ) : ℕ := 1000000^(p+q+r+s+t)

theorem gyp_div {a b c d : ℕ} {x y : ℚ} (hx : gerRep a b x) (hy : gerRep c d y)
    (pos : 0 < y) : gerRep (a*d) (b*c) (x/y) := by
  have cp : 0 < c := by
    by_contra! zero
    have eq := hy.2
    rw [Nat.eq_zero_of_le_zero zero, Nat.cast_zero, zero_div] at eq
    exact pos.ne eq
  have inv : gerRep d c y⁻¹ := ⟨cp, by rw [←hy.2, inv_div]⟩
  rw [div_eq_mul_inv]
  exact ger_mul hx inv

theorem gyp_rate : gerRep 160001 160000 flbRate := by norm_num [gerRep, flbRate]

theorem gyp_ratio (v : ChvVector) :
    gerRep (2*2^fmtBits v) (3*chvProduct 53 v) (fmtRatio v) := by
  constructor
  · unfold chvProduct
    positivity
  · simp [fmtRatio, csmRatio]

theorem gyp_premium (j : EybMode) (w : ℕ) :
    gerRep (1000000 + ffwP j w) 1000000 (ffwRate j w) := by
  norm_num [gerRep, ffwRate]

theorem gyp_mu (j : EybMode) (p q r s t : ℕ) :
    gerRep (gypNum j p q r s t) (gypDen p q r s t) (fmtMu j (p,q,r,s,t)) := by
  have h := ger_mul (ger_pow (gyp_premium j 11) p) (ger_pow (gyp_premium j 17) q)
  have h1 := ger_mul h (ger_pow (gyp_premium j 19) r)
  have h2 := ger_mul h1 (ger_pow (gyp_premium j 53) s)
  have h3 := ger_mul h2 (ger_pow (gyp_premium j 79) t)
  have eq : fmtMu j (p,q,r,s,t) = ffwRate j 11^p * ffwRate j 17^q *
      ffwRate j 19^r * ffwRate j 53^s * ffwRate j 79^t := by
    simp [fmtMu, crlLabels, fmtGet, mul_assoc]
  rw [eq]
  simp only [gypDen, pow_add]
  cases j <;> exact h3

#print axioms gyp_div
#print axioms gyp_rate
#print axioms gyp_ratio
#print axioms gyp_premium
#print axioms gyp_mu

end FiveSeedForest
