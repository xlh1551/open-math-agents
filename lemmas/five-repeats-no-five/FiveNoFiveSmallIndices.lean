import FiveIndexExtraPrimes
import FiveNoFiveComplementIndices
import FiveNoFiveResult
namespace FiveNoFive
open FiveIndexCertificate
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
theorem additionalIndex151 : BadIndex 151 := by
  apply badIndex (q := 18717738334417) prime18717738334417 (by decide) (power_div (fuel := 8) (by decide) (by decide) (by decide +kernel))
  apply block_complement (u := 2351) prime18717738334417 (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide +kernel
theorem additionalIndex457 : BadIndex 457 := by
  apply badIndex (q := 6885357560205319573060633896800918448254904729193) prime6885357560205319573060633896800918448254904729193 (by decide) (power_div (fuel := 9) (by decide) (by decide) (by decide +kernel))
  apply block_complement (u := 1451) prime6885357560205319573060633896800918448254904729193 (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide +kernel
theorem additionalIndex613 : BadIndex 613 := by
  apply badIndex (q := 6288254243965628477636023561015424303471232712386461634292714267317577) prime6288254243965628477636023561015424303471232712386461634292714267317577 (by decide) (power_div (fuel := 10) (by decide) (by decide) (by decide +kernel))
  apply block_step prime6288254243965628477636023561015424303471232712386461634292714267317577 (by decide) (by decide) prime10027185908929463015674170150907686075601341000523807 (by decide) (by decide +kernel)
  exact block_square (r := 7) prime10027185908929463015674170150907686075601341000523807 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem additionalIndex643 : BadIndex 643 := by
  apply badIndex (q := 1081756861144651) prime1081756861144651 (by decide) (power_div (fuel := 10) (by decide) (by decide) (by decide +kernel))
  apply block_step prime1081756861144651 (by decide) (by decide) prime87523 (by decide) (by decide +kernel)
  apply block_complement (u := 21881) prime87523 (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide +kernel
theorem additionalIndex1327 : BadIndex 1327 := by
  apply badIndex (q := 7963) prime7963 (by decide) (power_div (fuel := 11) (by decide) (by decide) (by decide +kernel))
  exact block_step prime7963 (by decide) (by decide) (by norm_num1 : Nat.Prime 181) (by decide) (by decide) stop181
theorem additionalIndex49 : BadIndex 49 := by
  apply badIndex (q := 4363953127297) prime4363953127297 (by decide) (power_div (fuel := 6) (by decide) (by decide) (by decide +kernel))
  apply block_step prime4363953127297 (by decide) (by decide) prime829 (by decide) (by decide +kernel)
  apply block_complement (u := 5) prime829 (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide +kernel
def additionalIndices : List ℕ := [151,457,613,643,1327,49]
theorem excluded_extra : ∀ d ∈ additionalIndices, BadIndex d := by
  intro d hd
  simp only [additionalIndices,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
  · exact additionalIndex151
  · exact additionalIndex457
  · exact additionalIndex613
  · exact additionalIndex643
  · exact additionalIndex1327
  · exact additionalIndex49
end FiveNoFive
