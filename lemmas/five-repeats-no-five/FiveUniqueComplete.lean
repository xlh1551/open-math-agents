import FiveUniqueUniversal
import FiveUniqueLeaf0
import FiveUniqueLeaf1
import FiveUniqueLeaf2
import FiveUniqueLeaf3
import FiveUniqueLeaf4
namespace FiveNoFive

theorem excluded_41_exponent_two {n : ℕ} {S : Finset ℕ} (D : Data n S) (shape : S={11,17,19,41,79})
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (e11 : n.factorization 11=2) : False := by
  have base := universal_cover D (shape.trans (by decide)) big h13 e11
  by_cases a : 373∣n
  · by_cases b : 6277∣n
    · exact closeLeaf4 D shape big h13 e11 a b base
    · by_cases c : 4831∣n
      · by_cases d : 2503∣n
        · exact closeLeaf3 D shape big h13 e11 a d c b base
        · exact closeLeaf2 D shape big h13 e11 a c d b base
      · exact closeLeaf1 D shape big h13 e11 a c b base
  · exact closeLeaf0 D shape big h13 e11 a base

private theorem even_floor {j : ℕ} (lo : 2≤j) (ev : j%2=0) (ne : j≠2) : 4≤j := by omega

theorem four_le_exp11_of_41 {n : ℕ} {S : Finset ℕ} (D : Data n S) (shape : S={11,17,19,41,79})
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) : 4≤n.factorization 11 := by
  have pm : 11∈S := by rw [shape];decide
  have lower := ((by norm_num1 : Nat.Prime 11).pow_dvd_iff_le_factorization D.perfect.2.ne').mp ((D.repeated 11).mp pm).2.2
  have even := all_repeated_even D pm
  have ne := excluded_41_exponent_two D shape big h13
  exact even_floor lower even ne
end FiveNoFive
