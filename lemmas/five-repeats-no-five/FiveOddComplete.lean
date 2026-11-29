import FiveUniqueComplete
import FiveOddUniversal
import FiveOddLeaf0
import FiveOddLeaf1
import FiveOddLeaf2
import FiveNoFiveNewLevels
namespace FiveNoFive
theorem excluded_two_mod_four_41 {n : ℕ} {S : Finset ℕ} (D : Data n S) (shape : S={11,17,19,41,79})
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (mode : n.factorization 11%4=2) : False := by
  have ne2 := excluded_41_exponent_two D shape big h13
  have base := odd_cover D (shape.trans (by decide)) big h13
  by_cases h : 6277∣n
  · exact closeOddLeaf2 D shape big h13 mode ne2 h base
  · by_cases d : 4831∣n
    · exact closeOddLeaf1 D shape big h13 mode ne2 d h base
    · exact closeOddLeaf0 D shape big h13 mode ne2 d h base
private theorem div_four {u : ℕ} (ev : u%2=0) (no : u%4≠2) : 4∣u := by omega

theorem exp11_2048_of_41 {n : ℕ} {S : Finset ℕ} (D : Data n S) (shape : S={11,17,19,41,79})
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) : 2048∣n.factorization 11 := by
  have pm : 11∈S := by rw [shape];decide
  have h2 := div_four (all_repeated_even D pm) (excluded_two_mod_four_41 D shape big h13)
  have h3 : 8∣n.factorization 11 := by
    by_contra no
    exact level11_2 D pm (n.factorization 11/4) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h4 : 16∣n.factorization 11 := by
    by_contra no
    exact level11_3 D pm (n.factorization 11/8) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h5 : 32∣n.factorization 11 := by
    by_contra no
    exact level11_4 D pm (n.factorization 11/16) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h6 : 64∣n.factorization 11 := by
    by_contra no
    exact level11_5 D pm (n.factorization 11/32) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h7 : 128∣n.factorization 11 := by
    by_contra no
    exact newLevel11x6 D pm (n.factorization 11/64) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h8 : 256∣n.factorization 11 := by
    by_contra no
    exact level11_7 D pm (n.factorization 11/128) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h9 : 512∣n.factorization 11 := by
    by_contra no
    exact extra11_8 D pm (n.factorization 11/256) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h10 : 1024∣n.factorization 11 := by
    by_contra no
    exact newLevel11x9 D pm (n.factorization 11/512) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h11 : 2048∣n.factorization 11 := by
    by_contra no
    exact newLevel11x10 D pm (n.factorization 11/1024) (Nat.odd_iff.mpr (by omega)) (by omega)
  exact h11
end FiveNoFive
