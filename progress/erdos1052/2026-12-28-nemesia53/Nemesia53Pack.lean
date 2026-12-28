import Nemesia53Table

namespace FiveSeedForest

set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

/-- Compute a possible catalogue in increasing order, keeping a row only
when every listed child occurs earlier. The filter is checked separately. -/
def nmxCatalogue (b : Bool) (M : List (List ℕ)) : List MyxRow :=
  (myxUniverse.foldl (fun (acc : List MyxRow) x =>
    if M.any (fun A => !(A.contains x.1)) &&
        (!b || (x.1+1)%11 != 0 || x.1 == 43 || x.1 == 373) &&
        x.2.2.all (fun q => acc.any (fun v => v.1 == q)) then x::acc else acc) []).reverse

def nmxPack (f : ℕ → ℕ) : ℕ :=
  (List.range 51).foldr (fun e z => f e + nmxRadix * z) 0

/-- Build integer lower bounds from right to left. Only the independent
validator is used to justify the resulting bounds. -/
def nmxBuild (L : ℕ) (R : List MyxRow) : List ℕ :=
  R.foldr (fun x zs =>
    (nmxPack fun e =>
      if x.2.1 ≤ e then
        min (nmxCell zs e) (x.1 * nmxCell zs (e-x.2.1) / (x.1+1))
      else nmxCell zs e) :: zs)
    [nmxPack fun e => nmxScale * (L^e * (2^28)^11) / ((L+1)^e * (2^28+1)^11)]

def nmxCheck (b : Bool) (M : List (List ℕ)) : Bool :=
  let R := nmxCatalogue b M
  let W := nrxRows 22000 R
  decide (myxFilter b M R) && nmxTable 22000 W (nmxBuild 22000 W)

theorem nmx_low_01 : nmxCheck true (mmxLowGroups[0]!).2 = true := by
  decide +kernel

theorem nmx_low_02 : nmxCheck true (mmxLowGroups[1]!).2 = true := by
  decide +kernel

theorem nmx_low_03 : nmxCheck true (mmxLowGroups[2]!).2 = true := by
  decide +kernel

theorem nmx_low_04 : nmxCheck true (mmxLowGroups[3]!).2 = true := by
  decide +kernel

theorem nmx_low_05 : nmxCheck true (mmxLowGroups[4]!).2 = true := by
  decide +kernel

theorem nmx_low_06 : nmxCheck true (mmxLowGroups[5]!).2 = true := by
  decide +kernel

theorem nmx_low_07 : nmxCheck true (mmxLowGroups[6]!).2 = true := by
  decide +kernel

theorem nmx_low_08 : nmxCheck true (mmxLowGroups[7]!).2 = true := by
  decide +kernel

theorem nmx_low_09 : nmxCheck true (mmxLowGroups[8]!).2 = true := by
  decide +kernel

theorem nmx_low_10 : nmxCheck true (mmxLowGroups[9]!).2 = true := by
  decide +kernel

theorem nmx_low_11 : nmxCheck true (mmxLowGroups[10]!).2 = true := by
  decide +kernel

theorem nmx_all_low : ∀ z ∈ mmxLowGroups, nmxCheck true z.2 = true := by
  simp only [mmxLowGroups, List.forall_mem_cons]
  exact ⟨nmx_low_01, nmx_low_02, nmx_low_03, nmx_low_04, nmx_low_05, nmx_low_06,
    nmx_low_07, nmx_low_08, nmx_low_09, nmx_low_10, nmx_low_11, by simp⟩

theorem nmx_high_01 : nmxCheck false (mmxHighGroups[0]!).2 = true := by
  decide +kernel

theorem nmx_high_02 : nmxCheck false (mmxHighGroups[1]!).2 = true := by
  decide +kernel

theorem nmx_high_03 : nmxCheck false (mmxHighGroups[2]!).2 = true := by
  decide +kernel

theorem nmx_high_04 : nmxCheck false (mmxHighGroups[3]!).2 = true := by
  decide +kernel

theorem nmx_high_05 : nmxCheck false (mmxHighGroups[4]!).2 = true := by
  decide +kernel

theorem nmx_high_06 : nmxCheck false (mmxHighGroups[5]!).2 = true := by
  decide +kernel

theorem nmx_high_07 : nmxCheck false (mmxHighGroups[6]!).2 = true := by
  decide +kernel

theorem nmx_high_08 : nmxCheck false (mmxHighGroups[7]!).2 = true := by
  decide +kernel

theorem nmx_high_09 : nmxCheck false (mmxHighGroups[8]!).2 = true := by
  decide +kernel

theorem nmx_high_10 : nmxCheck false (mmxHighGroups[9]!).2 = true := by
  decide +kernel

theorem nmx_high_11 : nmxCheck false (mmxHighGroups[10]!).2 = true := by
  decide +kernel

theorem nmx_all_high : ∀ z ∈ mmxHighGroups, nmxCheck false z.2 = true := by
  simp only [mmxHighGroups, List.forall_mem_cons]
  exact ⟨nmx_high_01, nmx_high_02, nmx_high_03, nmx_high_04, nmx_high_05, nmx_high_06,
    nmx_high_07, nmx_high_08, nmx_high_09, nmx_high_10, nmx_high_11, by simp⟩

theorem nmx_catalogues (b : Bool) {v : ChvVector} {M : List (List ℕ)}
    (hit : (v,M) ∈ mmxGroups b) :
    let R := nmxCatalogue b M
    let W := nrxRows 22000 R
    myxFilter b M R ∧ nmxTable 22000 W (nmxBuild 22000 W) = true := by
  have ok : nmxCheck b M = true := by
    cases b
    · exact nmx_all_high (v,M) hit
    · exact nmx_all_low (v,M) hit
  simpa only [nmxCheck, Bool.and_eq_true, decide_eq_true_eq] using ok

#print axioms nmx_low_01
#print axioms nmx_low_02
#print axioms nmx_low_03
#print axioms nmx_low_04
#print axioms nmx_low_05
#print axioms nmx_low_06
#print axioms nmx_low_07
#print axioms nmx_low_08
#print axioms nmx_low_09
#print axioms nmx_low_10
#print axioms nmx_low_11
#print axioms nmx_all_low
#print axioms nmx_high_01
#print axioms nmx_high_02
#print axioms nmx_high_03
#print axioms nmx_high_04
#print axioms nmx_high_05
#print axioms nmx_high_06
#print axioms nmx_high_07
#print axioms nmx_high_08
#print axioms nmx_high_09
#print axioms nmx_high_10
#print axioms nmx_high_11
#print axioms nmx_all_high
#print axioms nmx_catalogues

end FiveSeedForest
