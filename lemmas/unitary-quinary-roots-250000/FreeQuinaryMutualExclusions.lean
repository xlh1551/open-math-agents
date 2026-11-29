import FreeQuinary2539
namespace FourEightSupplier
open EvenFiveSource

theorem excludes_both {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : n.factorization 5%8=4)
    (z : 21193∣1+5^n.factorization 5) :
    ¬11113∣1+5^n.factorization 5 ∧ ¬12073∣1+5^n.factorization 5 := by
  have C := freeRules h hs four
  have t := C.root (by norm_num : Nat.Prime 21193) (by decide) (by decide) z
  have a := C.child t (by norm_num : Nat.Prime 10597) (by decide) (by decide) (by decide)
  constructor
  · intro first
    have p := C.root (by norm_num : Nat.Prime 11113) (by decide) (by decide) first
    have b := C.child p (by norm_num : Nat.Prime 5557) (by decide) (by decide) (by decide)
    exact (by decide : 10597≠5557) (C.unique a b (by decide : Nat.Prime 7) (by decide) (by decide) (by decide) (by decide))
  · intro sec
    have p := C.root (by norm_num : Nat.Prime 12073) (by decide) (by decide) sec
    have b := C.child p (by norm_num : Nat.Prime 6037) (by decide) (by decide) (by decide)
    have c := C.child b (by norm_num : Nat.Prime 3019) (by decide) (by decide) (by decide)
    have f := C.child c (by norm_num : Nat.Prime 151) (by decide) (by decide) (by decide)
    have g := C.child a (by norm_num : Nat.Prime 757) (by decide) (by decide) (by decide)
    have i := C.child g (by norm_num : Nat.Prime 379) (by decide) (by decide) (by decide)
    exact (by decide : 379≠151) (C.unique i f (by norm_num : Nat.Prime 19) (by decide) (by decide) (by decide) (by decide))

theorem seed_from_index {n r q : ℕ} (four : n.factorization 5%8=4) (dv : r∣n.factorization 5/4)
    (atIndex : q∣1+5^(4*r)) : q∣1+5^n.factorization 5 := by
  have inc := index_component four dv
  rw [show (625:ℕ)=5^4 by decide,←pow_mul,Nat.add_comm] at inc
  exact atIndex.trans inc

theorem incompatible_indices {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : n.factorization 5%8=4)
    (dv : 883∣n.factorization 5/4) : ¬463∣n.factorization 5/4 ∧ ¬503∣n.factorization 5/4 := by
  have hit := seed_from_index four dv (show 21193∣1+5^(4*883) from divisor_of_power (fuel:=12) (by decide) (by decide) (by decide +kernel))
  obtain ⟨a,b⟩ := excludes_both h hs four hit
  exact ⟨fun av => a (seed_from_index four av (by apply divisor_of_power (fuel:=12) (by decide) (by decide);decide +kernel)),
    fun bv => b (seed_from_index four bv (by apply divisor_of_power (fuel:=12) (by decide) (by decide);decide +kernel))⟩

def smallSeedFactors (n : ℕ) := (oddSeedFactors n).filter (fun q => q≤250000)

theorem at_most_three {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : n.factorization 5%8=4) :
    (smallSeedFactors n).card≤3 := by
  classical
  have detail {q : ℕ} (mem : q∈smallSeedFactors n) :
      q∣1+5^n.factorization 5 ∧ q∈([313,11113,12073,21193] : List ℕ) := by
    obtain ⟨qm,cut⟩ := Finset.mem_filter.mp mem
    obtain ⟨q2,orig⟩ := Finset.mem_erase.mp qm
    obtain ⟨qp,sd,_⟩ := Nat.mem_primeFactors.mp orig
    exact ⟨sd,four_small_prime_possibilities h hs four qp q2 sd cut⟩
  by_cases last : 21193∣1+5^n.factorization 5
  · obtain ⟨a,b⟩ := excludes_both h hs four last
    have inc : smallSeedFactors n ⊆ ({313,21193}:Finset ℕ) := by
      intro q qm
      obtain ⟨qd,qi⟩ := detail qm
      simp only [List.mem_cons,List.not_mem_nil,or_false] at qi
      rcases qi with rfl|rfl|rfl|rfl
      · decide
      · exact (a qd).elim
      · exact (b qd).elim
      · decide
    exact (Finset.card_le_card inc).trans (by decide)
  · have inc : smallSeedFactors n ⊆ ({313,11113,12073}:Finset ℕ) := by
      intro q qm
      obtain ⟨qd,qi⟩ := detail qm
      simp only [List.mem_cons,List.not_mem_nil,or_false] at qi
      rcases qi with rfl|rfl|rfl|rfl <;> first | decide | exact (last qd).elim
    exact (Finset.card_le_card inc).trans (by decide)
end FourEightSupplier
