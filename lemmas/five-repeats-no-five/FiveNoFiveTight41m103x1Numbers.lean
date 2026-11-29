import FiveNoFiveTight41m103x1Data
namespace FiveNoFive
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
theorem ok41m103x1 : cgroups41m103x1.all (Cell.valid cset41m103x1)=true := by decide +kernel
theorem cdigits41m103x1 {n : ℕ} {S : Finset ℕ} (D : Data n S) (set : S=cset41m103x1.toFinset) :
    ∀k∈(csmooth41m103x1.map Prod.fst).toFinset,k≠0 ∧ (2*k≤16383+1 ∨ 2*k-1∉ordinary n S) ∧ k.primeFactors⊆insert 2 S := by
  apply known_excluded (m:=1740696368459347209757231015050037112979562338655957750873091186800400819053511143142039442123607748814503490588559669146486649150109012004019634176) D csmooth41m103x1 (by decide +kernel)
  rw [set];exact product_basis (insert 2 cset41m103x1.toFinset) (by decide +kernel) 20
theorem crecip41m103x1 : reciprocal (csmooth41m103x1.map Prod.fst).toFinset=(159908807372685472049106532275087/62460617352636034344565529903104:ℚ) := by
  rw [reciprocal_increasing _ (by decide +kernel : (csmooth41m103x1.map Prod.fst).IsChain (· < ·))]
  decide +kernel
theorem ccap41m103x1 : 2*(((terminalEntries cgroups41m103x1).length:ℚ)/16383+terminalRatio 16383*(geomTotal (insert 2 cset41m103x1.toFinset)-reciprocal (csmooth41m103x1.map Prod.fst).toFinset))≤(2489/500000:ℚ) := by rw [crecip41m103x1];decide +kernel
theorem ctotal41m103x1 : (1+1/(2:ℚ)^25)*repeatCeiling cset41m103x1.toFinset (fun p : ℕ => if p=11 then 2 else 4)*cellProduct cgroups41m103x1<2*(1-(2489/500000:ℚ)) := by decide +kernel
end FiveNoFive
