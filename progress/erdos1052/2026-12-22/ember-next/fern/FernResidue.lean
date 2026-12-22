import FernLower

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fern_divisor (odd : Odd e) (dvd : d∣2^e+1) : d%8=1 ∨ d%8=3 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have pos := Nat.pos_of_dvd_of_pos dvd (Nat.succ_pos _)
    by_cases small : d=1
    · exact Or.inl (by omega)
    by_cases dp : d.Prime
    · have ne : d≠2 := by
        have := dvd_pow_self 2 (by have := Nat.odd_iff.mp odd;omega : e≠0)
        intro eq
        rw [eq] at dvd
        omega
      exact violet_eight dp ne odd dvd
    obtain ⟨a,⟨b,eq⟩,big,lt⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega)).mp dp
    have bp : 0<b := by by_contra! no;rw [show b=0 by omega,mul_zero] at eq;omega
    have lb : b<d := by have := Nat.mul_le_mul_right b big;omega
    have la := ih a lt (dvd_trans ⟨b,eq⟩ dvd)
    have rb := ih b lb (dvd_trans ⟨a,by rw [eq,mul_comm]⟩ dvd)
    rw [eq,Nat.mul_mod]
    rcases la with h|h <;> rcases rb with g|g <;> rw [h,g] <;> decide

theorem fern_path (F : NettleForest) (path : ∀p∈F.nodes,(F.kids p).card≤1)
    (dm : d∈F.nodes) (odd : Odd e) (dvd : d∣2^e+1) : d%8=1 ∧ 25≤d := by
  obtain ⟨v,x,link,lt,hx⟩ := nettle_step F path dm
  have mod := F.residue d dm
  have big := F.large d dm
  have ox : x%2=1 ∧ x%3=1 := by
    rcases hx with rfl|mem
    · decide
    exact ⟨nettle_odd F mem,F.residue x mem⟩
  have res := fern_divisor odd dvd
  by_cases high : 3≤v
  · have dv : 8∣d+1 := by
      rw [link]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 high) _
    omega
  interval_cases v <;> omega

#print axioms fern_divisor
#print axioms fern_path

end FiveSeedForest
