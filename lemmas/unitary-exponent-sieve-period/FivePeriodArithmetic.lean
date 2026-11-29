import FivePeriodData
import FiveSieveFoldBlock0
import FiveSieveFoldBlock1
import FiveSieveFoldBlock2
import FiveSieveFoldBlock3
import FiveSieveFoldBlock4
import FiveSieveFoldBlock5
import FiveSieveFoldBlock6
import FiveSieveFoldBlock7
import FiveSieveFoldBlock8
import FiveSieveFoldBlock9
import FiveSieveFoldBlock10
import FiveSieveFoldBlock11
import FiveSieveFoldBlock12
import FiveSieveFoldBlock13
import FiveSieveFoldBlock14
import FiveSieveFoldBlock15
import FiveSieveFoldBlock16
import FiveSieveFoldBlock17
import FiveSieveFoldBlock18
import FiveSieveFoldBlock19
import FiveSieveFoldBlock20
import FiveSieveFoldBlock21
import FiveSieveFoldBlock22
import FiveSieveFoldBlock23
import FiveSieveFoldBlock24
set_option maxRecDepth 32768
set_option maxHeartbeats 1800000
namespace FiveLeafProduct

def binarySievePeriod : ℕ := 4*forbiddenOddPrimes.prod

private theorem combine {X Y : List (ℕ×ℕ)} {a b c : SieveState}
    (h : (X.map Prod.fst).foldl sieveStep a=b) (g : (Y.map Prod.fst).foldl sieveStep b=c) :
    ((X++Y).map Prod.fst).foldl sieveStep a=c := by
  rw [List.map_append,List.foldl_append,h,g]

private theorem raw_fold :
    (periodRows.map Prod.fst).foldl sieveStep sieveState0=sieveState25 :=
  @combine (periodBlock0 ++ periodBlock1 ++ periodBlock2 ++ periodBlock3 ++ periodBlock4 ++ periodBlock5 ++ periodBlock6 ++ periodBlock7 ++ periodBlock8 ++ periodBlock9 ++ periodBlock10 ++ periodBlock11 ++ periodBlock12 ++ periodBlock13 ++ periodBlock14 ++ periodBlock15 ++ periodBlock16 ++ periodBlock17 ++ periodBlock18 ++ periodBlock19 ++ periodBlock20 ++ periodBlock21 ++ periodBlock22 ++ periodBlock23) periodBlock24 sieveState0 sieveState24 sieveState25 (@combine (periodBlock0 ++ periodBlock1 ++ periodBlock2 ++ periodBlock3 ++ periodBlock4 ++ periodBlock5 ++ periodBlock6 ++ periodBlock7 ++ periodBlock8 ++ periodBlock9 ++ periodBlock10 ++ periodBlock11 ++ periodBlock12 ++ periodBlock13 ++ periodBlock14 ++ periodBlock15 ++ periodBlock16 ++ periodBlock17 ++ periodBlock18 ++ periodBlock19 ++ periodBlock20 ++ periodBlock21 ++ periodBlock22) periodBlock23 sieveState0 sieveState23 sieveState24 (@combine (periodBlock0 ++ periodBlock1 ++ periodBlock2 ++ periodBlock3 ++ periodBlock4 ++ periodBlock5 ++ periodBlock6 ++ periodBlock7 ++ periodBlock8 ++ periodBlock9 ++ periodBlock10 ++ periodBlock11 ++ periodBlock12 ++ periodBlock13 ++ periodBlock14 ++ periodBlock15 ++ periodBlock16 ++ periodBlock17 ++ periodBlock18 ++ periodBlock19 ++ periodBlock20 ++ periodBlock21) periodBlock22 sieveState0 sieveState22 sieveState23 (@combine (periodBlock0 ++ periodBlock1 ++ periodBlock2 ++ periodBlock3 ++ periodBlock4 ++ periodBlock5 ++ periodBlock6 ++ periodBlock7 ++ periodBlock8 ++ periodBlock9 ++ periodBlock10 ++ periodBlock11 ++ periodBlock12 ++ periodBlock13 ++ periodBlock14 ++ periodBlock15 ++ periodBlock16 ++ periodBlock17 ++ periodBlock18 ++ periodBlock19 ++ periodBlock20) periodBlock21 sieveState0 sieveState21 sieveState22 (@combine (periodBlock0 ++ periodBlock1 ++ periodBlock2 ++ periodBlock3 ++ periodBlock4 ++ periodBlock5 ++ periodBlock6 ++ periodBlock7 ++ periodBlock8 ++ periodBlock9 ++ periodBlock10 ++ periodBlock11 ++ periodBlock12 ++ periodBlock13 ++ periodBlock14 ++ periodBlock15 ++ periodBlock16 ++ periodBlock17 ++ periodBlock18 ++ periodBlock19) periodBlock20 sieveState0 sieveState20 sieveState21 (@combine (periodBlock0 ++ periodBlock1 ++ periodBlock2 ++ periodBlock3 ++ periodBlock4 ++ periodBlock5 ++ periodBlock6 ++ periodBlock7 ++ periodBlock8 ++ periodBlock9 ++ periodBlock10 ++ periodBlock11 ++ periodBlock12 ++ periodBlock13 ++ periodBlock14 ++ periodBlock15 ++ periodBlock16 ++ periodBlock17 ++ periodBlock18) periodBlock19 sieveState0 sieveState19 sieveState20 (@combine (periodBlock0 ++ periodBlock1 ++ periodBlock2 ++ periodBlock3 ++ periodBlock4 ++ periodBlock5 ++ periodBlock6 ++ periodBlock7 ++ periodBlock8 ++ periodBlock9 ++ periodBlock10 ++ periodBlock11 ++ periodBlock12 ++ periodBlock13 ++ periodBlock14 ++ periodBlock15 ++ periodBlock16 ++ periodBlock17) periodBlock18 sieveState0 sieveState18 sieveState19 (@combine (periodBlock0 ++ periodBlock1 ++ periodBlock2 ++ periodBlock3 ++ periodBlock4 ++ periodBlock5 ++ periodBlock6 ++ periodBlock7 ++ periodBlock8 ++ periodBlock9 ++ periodBlock10 ++ periodBlock11 ++ periodBlock12 ++ periodBlock13 ++ periodBlock14 ++ periodBlock15 ++ periodBlock16) periodBlock17 sieveState0 sieveState17 sieveState18 (@combine (periodBlock0 ++ periodBlock1 ++ periodBlock2 ++ periodBlock3 ++ periodBlock4 ++ periodBlock5 ++ periodBlock6 ++ periodBlock7 ++ periodBlock8 ++ periodBlock9 ++ periodBlock10 ++ periodBlock11 ++ periodBlock12 ++ periodBlock13 ++ periodBlock14 ++ periodBlock15) periodBlock16 sieveState0 sieveState16 sieveState17 (@combine (periodBlock0 ++ periodBlock1 ++ periodBlock2 ++ periodBlock3 ++ periodBlock4 ++ periodBlock5 ++ periodBlock6 ++ periodBlock7 ++ periodBlock8 ++ periodBlock9 ++ periodBlock10 ++ periodBlock11 ++ periodBlock12 ++ periodBlock13 ++ periodBlock14) periodBlock15 sieveState0 sieveState15 sieveState16 (@combine (periodBlock0 ++ periodBlock1 ++ periodBlock2 ++ periodBlock3 ++ periodBlock4 ++ periodBlock5 ++ periodBlock6 ++ periodBlock7 ++ periodBlock8 ++ periodBlock9 ++ periodBlock10 ++ periodBlock11 ++ periodBlock12 ++ periodBlock13) periodBlock14 sieveState0 sieveState14 sieveState15 (@combine (periodBlock0 ++ periodBlock1 ++ periodBlock2 ++ periodBlock3 ++ periodBlock4 ++ periodBlock5 ++ periodBlock6 ++ periodBlock7 ++ periodBlock8 ++ periodBlock9 ++ periodBlock10 ++ periodBlock11 ++ periodBlock12) periodBlock13 sieveState0 sieveState13 sieveState14 (@combine (periodBlock0 ++ periodBlock1 ++ periodBlock2 ++ periodBlock3 ++ periodBlock4 ++ periodBlock5 ++ periodBlock6 ++ periodBlock7 ++ periodBlock8 ++ periodBlock9 ++ periodBlock10 ++ periodBlock11) periodBlock12 sieveState0 sieveState12 sieveState13 (@combine (periodBlock0 ++ periodBlock1 ++ periodBlock2 ++ periodBlock3 ++ periodBlock4 ++ periodBlock5 ++ periodBlock6 ++ periodBlock7 ++ periodBlock8 ++ periodBlock9 ++ periodBlock10) periodBlock11 sieveState0 sieveState11 sieveState12 (@combine (periodBlock0 ++ periodBlock1 ++ periodBlock2 ++ periodBlock3 ++ periodBlock4 ++ periodBlock5 ++ periodBlock6 ++ periodBlock7 ++ periodBlock8 ++ periodBlock9) periodBlock10 sieveState0 sieveState10 sieveState11 (@combine (periodBlock0 ++ periodBlock1 ++ periodBlock2 ++ periodBlock3 ++ periodBlock4 ++ periodBlock5 ++ periodBlock6 ++ periodBlock7 ++ periodBlock8) periodBlock9 sieveState0 sieveState9 sieveState10 (@combine (periodBlock0 ++ periodBlock1 ++ periodBlock2 ++ periodBlock3 ++ periodBlock4 ++ periodBlock5 ++ periodBlock6 ++ periodBlock7) periodBlock8 sieveState0 sieveState8 sieveState9 (@combine (periodBlock0 ++ periodBlock1 ++ periodBlock2 ++ periodBlock3 ++ periodBlock4 ++ periodBlock5 ++ periodBlock6) periodBlock7 sieveState0 sieveState7 sieveState8 (@combine (periodBlock0 ++ periodBlock1 ++ periodBlock2 ++ periodBlock3 ++ periodBlock4 ++ periodBlock5) periodBlock6 sieveState0 sieveState6 sieveState7 (@combine (periodBlock0 ++ periodBlock1 ++ periodBlock2 ++ periodBlock3 ++ periodBlock4) periodBlock5 sieveState0 sieveState5 sieveState6 (@combine (periodBlock0 ++ periodBlock1 ++ periodBlock2 ++ periodBlock3) periodBlock4 sieveState0 sieveState4 sieveState5 (@combine (periodBlock0 ++ periodBlock1 ++ periodBlock2) periodBlock3 sieveState0 sieveState3 sieveState4 (@combine (periodBlock0 ++ periodBlock1) periodBlock2 sieveState0 sieveState2 sieveState3 (@combine (periodBlock0) periodBlock1 sieveState0 sieveState1 sieveState2 (foldBlock0_checked) foldBlock1_checked) foldBlock2_checked) foldBlock3_checked) foldBlock4_checked) foldBlock5_checked) foldBlock6_checked) foldBlock7_checked) foldBlock8_checked) foldBlock9_checked) foldBlock10_checked) foldBlock11_checked) foldBlock12_checked) foldBlock13_checked) foldBlock14_checked) foldBlock15_checked) foldBlock16_checked) foldBlock17_checked) foldBlock18_checked) foldBlock19_checked) foldBlock20_checked) foldBlock21_checked) foldBlock22_checked) foldBlock23_checked) foldBlock24_checked

private theorem add_initial (L : List ℕ) :
    (2::3::L).foldl sieveStep ⟨true,0,0,1,1⟩=L.foldl sieveStep sieveState0 := rfl

private theorem full_sieve_fold :
    (2::forbiddenOddPrimes).foldl sieveStep ⟨true,0,0,1,1⟩=sieveState25 :=
  (add_initial (periodRows.map Prod.fst)).trans raw_fold

private theorem arithmetic_sound (L : List ℕ) (s : SieveState)
    (cert : (2::L).foldl sieveStep ⟨true,0,0,1,1⟩=s)
    (checked : s.valid=true ∧ s.count=786 ∧ 10000*s.numerator<537*(2*s.denominator)) :
    (2::L).Nodup ∧ L.length=785 ∧
    10000*((2::L).map (fun p => p-1)).prod<537*(4*L.prod) := by
  obtain ⟨valid,ct,lt⟩ := checked
  have good : ((2::L).foldl sieveStep ⟨true,0,0,1,1⟩).valid=true := by rw [cert,valid]
  obtain ⟨_,nodup,_,count,num,den⟩ := sieveFold_sound _ _ good
  rw [cert] at count num den
  simp only [Nat.zero_add,List.length_cons] at count
  simp only [Nat.one_mul] at num den
  rw [num,den] at lt
  refine ⟨nodup,by omega,?_⟩
  simpa only [List.prod_cons,←Nat.mul_assoc] using lt

theorem period_arithmetic :
    (2::forbiddenOddPrimes).Nodup ∧ forbiddenOddPrimes.length=785 ∧
      10000*((2::forbiddenOddPrimes).map (fun p => p-1)).prod<537*binarySievePeriod :=
  arithmetic_sound forbiddenOddPrimes sieveState25 full_sieve_fold (by decide +kernel)

end FiveLeafProduct
