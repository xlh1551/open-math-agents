import Five541Leaf0
import Five541Leaf1
import Five541Leaf2
import Five541Leaf3
import Five541Leaf4
import Five541Leaf5
import Five541Leaf6
import Five541Leaf7
import Five541Leaf8
import FiveOddUniversal
namespace FiveNoFive
theorem forced541_of_41 {n : ℕ} {S : Finset ℕ} (D : Data n S) (shape : S={11,17,19,41,79})
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) : 541∣n := by
  by_contra x541
  have base := odd_cover D (shape.trans (by decide)) big h13
  by_cases d6277 : 6277∣n
  ·
    by_cases d487 : 487∣n
    ·
      by_cases d4831 : 4831∣n
      ·
        exact close541Leaf8 D shape big h13 d487 d4831 d6277 x541 base
      · have x4831 := d4831
        exact close541Leaf7 D shape big h13 d487 d6277 x541 x4831 base
    · have x487 := d487
      exact close541Leaf6 D shape big h13 d6277 x487 x541 base
  · have x6277 := d6277
    by_cases d487 : 487∣n
    ·
      by_cases d4831 : 4831∣n
      ·
        by_cases d1303 : 1303∣n
        ·
          have d163 : 163∣n := ordinary_successor D (by norm_num1 : Nat.Prime 1303) (by decide) (outside_actual D (by decide)) d1303 (by norm_num1) (by decide) (by decide)
          by_cases d5503 : 5503∣n
          ·
            exact close541Leaf5 D shape big h13 d163 d487 d1303 d4831 d5503 x541 x6277 base
          · have x5503 := d5503
            exact close541Leaf4 D shape big h13 d163 d487 d1303 d4831 x541 x5503 x6277 base
        · have x1303 := d1303
          exact close541Leaf3 D shape big h13 d487 d4831 x541 x1303 x6277 base
      · have x4831 := d4831
        by_cases d5737 : 5737∣n
        ·
          exact close541Leaf2 D shape big h13 d487 d5737 x541 x4831 x6277 base
        · have x5737 := d5737
          exact close541Leaf1 D shape big h13 d487 x541 x4831 x5737 x6277 base
    · have x487 := d487
      exact close541Leaf0 D shape big h13 x487 x541 x6277 base

theorem no11923_of_41 {n : ℕ} {S : Finset ℕ} (D : Data n S) (shape : S={11,17,19,41,79})
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) : ¬11923∣n := by
  intro d11923
  exact fork_blocked D (b:=541) (c:=11923) (r:=271) (by norm_num1) (by decide) (by decide) (forced541_of_41 D shape big h13)
    (by norm_num1) (by decide) (by decide) d11923 (by decide) (by norm_num1) (by decide) (by decide) (by decide) (by decide)

theorem only_two_small_binary {n q : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (mode : S={11,17,19,41,79} ∨ n.factorization 11=2)
    (qp : q.Prime) (q2 : q≠2) (cut : q≤100000) (hit : q∣2^(padicValNat 2 n)+1) : q=3 ∨ q=43 := by
  rcases mode with shape|e
  · rcases wide_binary_source D qp q2 cut hit with h|h|rfl
    · exact Or.inl h
    · exact Or.inr h
    · exact (no11923_of_41 D shape big h13 (to_n qp q2 (hit.trans (seed D)))).elim
  · exact wide_binary_source_of_two D qp q2 big h13 e cut hit
end FiveNoFive
#print axioms FiveNoFive.only_two_small_binary
