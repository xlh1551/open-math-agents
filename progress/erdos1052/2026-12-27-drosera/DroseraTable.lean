import DipsacusComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 160000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

/-- Each list of exhausted labels admits a separate patch to the binary
coefficients. Unlisted values retain their original Cotinus bounds. -/
def drsMask : ℕ → Finset ℕ
  | 0 => {11,17}
  | 1 => {11,19}
  | 2 => {11,17,19}
  | _ => crlLabels 53

def drsData : ℕ → List (ℕ × ℕ)
  | 0 => [(7, 570344), (13, 140688), (67, 31375), (103, 125500), (127, 4000),
      (211, 507813), (271, 563323), (421, 15625), (541, 126645), (823, 4000),
      (2143, 4000), (4327, 13158)]
  | 1 => [(7, 570344), (13, 140688), (67, 31712), (103, 125500), (151, 47023),
      (211, 507813), (271, 562960), (421, 15625), (541, 125920), (823, 4000),
      (1291, 15625), (2143, 14765), (4327, 7353), (4831, 504717), (8191, 504717),
      (9661, 9434), (16381, 9434)]
  | 2 => [(7, 570344), (13, 140688), (43, 10328), (67, 31375), (103, 125500),
      (127, 4000), (151, 47023), (211, 507813), (271, 562750), (421, 15625),
      (541, 125500), (607, 502000), (631, 4000), (823, 4000), (1213, 4000),
      (1291, 15625), (2143, 4000), (4327, 4000), (4831, 504717), (6277, 507813),
      (8191, 504717), (9661, 9434), (10111, 4000), (12553, 15625), (16381, 9434)]
  | _ => [(7, 570344), (13, 140688), (67, 31375), (103, 125500), (127, 4000),
      (271, 562750), (541, 125500), (607, 502000), (823, 4000), (967, 502000),
      (1213, 4000), (1933, 4000), (2143, 4000), (4327, 4000), (8191, 502000),
      (10111, 4000), (16381, 4000)]

def drsSmall : List ℕ := [2, 8, 14, 26, 32, 38, 44, 56, 62, 68, 74, 86, 92, 98, 104, 116, 122, 128, 134, 146, 152, 158, 164, 176, 182, 188, 194, 206, 212, 218, 224, 236, 242, 248, 254, 266, 272, 278, 284, 296, 302, 308, 314, 326, 332, 338, 344, 356, 362, 368, 374, 386, 392, 398, 404, 416, 422, 428, 434, 446, 452, 458, 464, 476, 482, 488, 494]

def drsOutside : List ℕ := [41,83,113,151,181,211,223,229,241] ++ ctiOutside

def drsDivs : List ℕ := [313,683] ++ ctiDivs

def drsKeys (i : ℕ) : List ℕ := (drsData i).map Prod.fst

def drsScale (i q : ℕ) : ℕ :=
  if q ∈ drsKeys i then ((drsData i).lookup q).getD 1000000 else ctiScale false q

abbrev drsRow (i q k : ℕ) : Prop :=
  2000000 ≤ k * drsScale i q ∨
  (∃ s ∈ drsMask i, s ∣ k) ∨
  (∃ p ∈ drsOutside, p ∣ k ∧ (p ≤ q ∨ p%6 ≠ 1)) ∨
  (∃ d ∈ drsDivs, 2 ≤ d ∧ d < q*k-1 ∧ d ∣ q*k-1) ∨
  1000000 + drsScale i (q*k-1) ≤ k * drsScale i q

abbrev drsCheck (i : ℕ) : Prop :=
  drsMask i ⊆ crlLabels 53 ∧
  ∀ q ∈ drsKeys i, 4000 ≤ drsScale i q ∧ drsScale i q ≤ ctiScale false q ∧
    ∀ k ∈ drsSmall, drsRow i q k

theorem drs_check : ∀ i ∈ [0,1,2,3], drsCheck i := by decide +kernel

theorem drs_small : ∀ k ∈ List.range 500, k%6 = 2 → ¬5 ∣ k → k ∈ drsSmall := by decide +kernel

theorem drs_outside : ∀ p ∈ drsOutside, Nat.Prime p ∧ p ≠ 2 ∧ p ∉ crlLabels 53 := by decide +kernel

#print axioms drs_check
#print axioms drs_small
#print axioms drs_outside

end FiveSeedForest
