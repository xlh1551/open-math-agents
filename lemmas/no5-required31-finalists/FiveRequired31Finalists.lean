import FiveRequired31Sound
import FiveRequired31Case121
import FiveRequired31Case187
import FiveRequired31Case209
import FiveRequired31Case289
import FiveRequired31Case323
import FiveRequired31Case451
import FiveRequired31Case583
import FiveRequired31Case697
import FiveRequired31Case779
import FiveRequired31Case869
import FiveRequired31Case1007
import FiveRequired31Case1343
import FiveRequired31Case1681
import FiveRequired31Case2809
import FiveRequired31Case3239
import FiveRequired31Case4187
import FiveRequired31Case6241

namespace Required31Table
open FiveSeedForest FiveNoFive FermatSquarefree Finset
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

private theorem prime7 : Nat.Prime 7 := by norm_num1
private theorem prime13 : Nat.Prime 13 := by norm_num1
private theorem prime31 : Nat.Prime 31 := by norm_num1
private theorem prime37 : Nat.Prime 37 := by norm_num1
private theorem prime43 : Nat.Prime 43 := by norm_num1
private theorem prime61 : Nat.Prime 61 := by norm_num1
private theorem prime67 : Nat.Prime 67 := by norm_num1
private theorem prime73 : Nat.Prime 73 := by norm_num1
private theorem prime103 : Nat.Prime 103 := by norm_num1
private theorem prime127 : Nat.Prime 127 := by norm_num1
private theorem prime151 : Nat.Prime 151 := by norm_num1
private theorem prime163 : Nat.Prime 163 := by norm_num1
private theorem prime211 : Nat.Prime 211 := by norm_num1
private theorem prime241 : Nat.Prime 241 := by norm_num1
private theorem prime271 : Nat.Prime 271 := by norm_num1
private theorem prime373 : Nat.Prime 373 := by norm_num1
private theorem prime421 : Nat.Prime 421 := by norm_num1
private theorem prime487 : Nat.Prime 487 := by norm_num1
private theorem prime541 : Nat.Prime 541 := by norm_num1
private theorem prime823 : Nat.Prime 823 := by norm_num1
private theorem prime1087 : Nat.Prime 1087 := by norm_num1
private theorem prime1303 : Nat.Prime 1303 := by norm_num1
private theorem prime1951 : Nat.Prime 1951 := by norm_num1
private theorem prime2683 : Nat.Prime 2683 := by norm_num1
private theorem prime3607 : Nat.Prime 3607 := by norm_num1
private theorem prime5503 : Nat.Prime 5503 := by norm_num1
private theorem prime7213 : Nat.Prime 7213 := by norm_num1
private theorem prime8191 : Nat.Prime 8191 := by norm_num1

private theorem pool_prime {P : Nat} (known : P ∈ prices) : ∀ q ∈ pool P, Nat.Prime q := by
  simp only [prices, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro q h
    simp only [pool, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime7
    · exact prime13
    · exact prime31
    · exact prime43
    · exact prime61
    · exact prime103
    · exact prime127
    · exact prime241
    · exact prime487
  · intro q h
    simp only [pool, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime7
    · exact prime13
    · exact prime31
    · exact prime43
    · exact prime61
    · exact prime67
    · exact prime103
    · exact prime127
    · exact prime271
    · exact prime373
    · exact prime487
    · exact prime541
    · exact prime823
    · exact prime1087
    · exact prime1951
  · intro q h
    simp only [pool, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime7
    · exact prime13
    · exact prime31
    · exact prime37
    · exact prime43
    · exact prime61
    · exact prime73
    · exact prime103
    · exact prime127
  · intro q h
    simp only [pool, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime7
    · exact prime13
    · exact prime31
    · exact prime61
    · exact prime67
    · exact prime103
    · exact prime127
  · intro q h
    simp only [pool, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime7
    · exact prime13
    · exact prime31
    · exact prime37
    · exact prime61
    · exact prime67
    · exact prime73
    · exact prime103
    · exact prime127
  · intro q h
    simp only [pool, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime7
    · exact prime13
    · exact prime31
    · exact prime43
    · exact prime61
    · exact prime103
    · exact prime127
    · exact prime163
    · exact prime487
    · exact prime823
    · exact prime1303
    · exact prime1951
    · exact prime2683
    · exact prime3607
    · exact prime5503
    · exact prime7213
    · exact prime8191
  · intro q h
    simp only [pool, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime7
    · exact prime13
    · exact prime31
    · exact prime43
    · exact prime61
    · exact prime103
    · exact prime127
  · intro q h
    simp only [pool, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime7
    · exact prime13
    · exact prime31
    · exact prime61
    · exact prime67
    · exact prime103
    · exact prime127
  · intro q h
    simp only [pool, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime7
    · exact prime13
    · exact prime31
    · exact prime37
    · exact prime61
    · exact prime73
    · exact prime103
    · exact prime127
    · exact prime151
    · exact prime163
    · exact prime487
  · intro q h
    simp only [pool, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime7
    · exact prime13
    · exact prime31
    · exact prime43
    · exact prime61
    · exact prime103
    · exact prime127
  · intro q h
    simp only [pool, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime7
    · exact prime13
    · exact prime31
    · exact prime37
    · exact prime61
    · exact prime73
    · exact prime103
    · exact prime127
    · exact prime151
    · exact prime211
    · exact prime421
    · exact prime487
  · intro q h
    simp only [pool, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime7
    · exact prime13
    · exact prime31
    · exact prime61
    · exact prime67
    · exact prime103
    · exact prime127
  · intro q h
    simp only [pool, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime7
    · exact prime13
    · exact prime31
    · exact prime61
    · exact prime103
    · exact prime127
  · intro q h
    simp only [pool, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime7
    · exact prime13
    · exact prime31
    · exact prime61
    · exact prime103
    · exact prime127
  · intro q h
    simp only [pool, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime7
    · exact prime13
    · exact prime31
    · exact prime61
    · exact prime103
    · exact prime127
  · intro q h
    simp only [pool, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime7
    · exact prime13
    · exact prime31
    · exact prime61
    · exact prime103
    · exact prime127
  · intro q h
    simp only [pool, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime7
    · exact prime13
    · exact prime31
    · exact prime61
    · exact prime103
    · exact prime127

private theorem exclude {n d P : Nat} {S : Finset Nat} (F : Data n S)
    (big : 25 ≤ padicValNat 2 n) (h13 : 13 ∣ n) (ids : d ∣ padicValNat 2 n)
    (prime : d.Prime) (other : d ≠ 7) (cheap : oddCost S (blockForest n S d) ≤ 2)
    (has31 : 31 ∈ blockForest n S d) (price : oddPrice S (blockForest n S d) = P)
    (known : P ∈ prices) : False := by
  have facts : ∀ p ∈ prices,
      128 ≤ bound p ∧ 3 ≤ bits p ∧ Odd (bits p) ∧ (pool p).Pairwise (· < ·) ∧
      (∏ q ∈ (pool p).toFinset, q) = (pool p).prod ∧ ∀ q ∈ pool p, q ≠ 2 ∧ outside q :=
    by decide +kernel
  obtain ⟨wide, min, odd, order, total, away⟩ := facts P known
  have props : ∀ q ∈ pool P, q.Prime ∧ q ≠ 2 ∧ outside q :=
    fun q hq => ⟨pool_prime known q hq, away q hq⟩
  apply required31_case_false F big h13 ids prime other cheap has31 price wide min odd order total props
  all_goals simp only [prices, List.mem_cons, List.not_mem_nil, or_false] at known
  all_goals rcases known with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Case121.cover
  · exact Case187.cover
  · exact Case209.cover
  · exact Case289.cover
  · exact Case323.cover
  · exact Case451.cover
  · exact Case583.cover
  · exact Case697.cover
  · exact Case779.cover
  · exact Case869.cover
  · exact Case1007.cover
  · exact Case1343.cover
  · exact Case1681.cover
  · exact Case2809.cover
  · exact Case3239.cover
  · exact Case4187.cover
  · exact Case6241.cover
  · exact Case121.checked
  · exact Case187.checked
  · exact Case209.checked
  · exact Case289.checked
  · exact Case323.checked
  · exact Case451.checked
  · exact Case583.checked
  · exact Case697.checked
  · exact Case779.checked
  · exact Case869.checked
  · exact Case1007.checked
  · exact Case1343.checked
  · exact Case1681.checked
  · exact Case2809.checked
  · exact Case3239.checked
  · exact Case4187.checked
  · exact Case6241.checked

/-- Once 31 belongs, the two-factor price is one of the three remaining values. -/
theorem two_cost_price_finalists {n d : Nat} {S : Finset Nat} (F : Data n S)
    (big : 25 ≤ padicValNat 2 n) (h13 : 13 ∣ n) (ids : d ∣ padicValNat 2 n)
    (prime : d.Prime) (other : d ≠ 7) (two : oddCost S (blockForest n S d) = 2)
    (has31 : 31 ∈ blockForest n S d) :
    let P := oddPrice S (blockForest n S d)
    P = 361 ∨ P = 901 ∨ P = 1501 := by
  intro P
  have dispatch : ∀ p ∈ DoublePrimeTable.prices, p ∈ prices ∨ p = 361 ∨ p = 901 ∨ p = 1501 :=
    by decide +kernel
  rcases dispatch P (price_pair_options F two) with rejected | finalists
  · exact False.elim (exclude F big h13 ids prime other (by omega) has31 rfl rejected)
  · exact finalists

end Required31Table

#print axioms Required31Table.two_cost_price_finalists
