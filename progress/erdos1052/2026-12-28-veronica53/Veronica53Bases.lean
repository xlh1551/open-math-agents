import Verbena53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n : ℕ} {S : Finset ℕ}

-- Local copies of the necessary Lucas certificates keep the finite index
-- exclusions independent of the longer FiveIndexPrimes import chain.

-- FiveIndexPrimes64.lean
theorem vrc_prime715827883 : Nat.Prime 715827883 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=30) (fs:=[(2,1),(3,1),(7,1),(11,1),(31,1),(151,1),(331,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

-- OddBinaryPrimeFacts0.lean
theorem vrc_prime116131 : Nat.Prime 116131 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=17) (fs:=[(2,1),(3,1),(5,1),(7,2),(79,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

theorem vrc_prime25781083 : Nat.Prime 25781083 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=25) (fs:=[(2,1),(3,1),(37,1),(116131,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact vrc_prime116131

theorem vrc_prime5419 : Nat.Prime 5419 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=13) (fs:=[(2,1),(3,2),(7,1),(43,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

theorem vrc_prime2932031007403 : Nat.Prime 2932031007403 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=42) (fs:=[(2,1),(3,1),(7,2),(43,1),(127,1),(337,1),(5419,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact vrc_prime5419

theorem vrc_prime768614336404564651 : Nat.Prime 768614336404564651 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=60) (fs:=[(2,1),(3,1),(5,2),(7,1),(11,1),(13,1),(31,1),(41,1),(61,1),(151,1),(331,1),(1321,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

-- OddBinaryPrimeFacts7.lean
theorem vrc_prime7327657 : Nat.Prime 7327657 := by
  apply FermatIndexClosure.prime_certificate (a:=19) (fuel:=23) (fs:=[(2,3),(3,2),(7,2),(31,1),(67,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

theorem vrc_prime11743 : Nat.Prime 11743 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=14) (fs:=[(2,1),(3,1),(19,1),(103,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

theorem vrc_prime281833 : Nat.Prime 281833 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=19) (fs:=[(2,3),(3,1),(11743,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact vrc_prime11743

theorem vrc_prime8191 : Nat.Prime 8191 := by
  apply FermatIndexClosure.prime_certificate (a:=17) (fuel:=13) (fs:=[(2,1),(3,2),(5,1),(7,1),(13,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

theorem vrc_prime121369 : Nat.Prime 121369 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=17) (fs:=[(2,3),(3,1),(13,1),(389,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

theorem vrc_prime22366891 : Nat.Prime 22366891 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=25) (fs:=[(2,1),(3,2),(5,1),(7,1),(13,1),(2731,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

theorem vrc_prime201487636602438195784363 : Nat.Prime 201487636602438195784363 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=78) (fs:=[(2,1),(3,1),(7,1),(79,1),(2731,1),(8191,1),(121369,1),(22366891,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact vrc_prime8191
  · exact vrc_prime121369
  · exact vrc_prime22366891

-- OddBinaryPrimeFacts0.lean

theorem vrc_prime174763 : Nat.Prime 174763 := by
  apply FermatIndexClosure.prime_certificate (a:=17) (fuel:=18) (fs:=[(2,1),(3,2),(7,1),(19,1),(73,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

-- OddBinaryPrimeFacts14.lean

theorem vrc_prime104124649 : Nat.Prime 104124649 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=27) (fs:=[(2,3),(3,1),(53,1),(109,1),(751,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

theorem vrc_prime92737 : Nat.Prime 92737 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=17) (fs:=[(2,6),(3,2),(7,1),(23,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

theorem vrc_prime649657 : Nat.Prime 649657 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=20) (fs:=[(2,3),(3,2),(7,1),(1289,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

theorem vrc_prime699053 : Nat.Prime 699053 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=20) (fs:=[(2,2),(174763,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num)
  · exact vrc_prime174763

theorem vrc_prime77158673929 : Nat.Prime 77158673929 := by
  apply FermatIndexClosure.prime_certificate (a:=11) (fuel:=37) (fs:=[(2,3),(3,3),(7,1),(73,1),(699053,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact vrc_prime699053

theorem vrc_lucas127 : Nat.Prime 56713727820156410577229101238628035243 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=126) (fs:=[(2,1),(3,2),(7,2),(19,1),(43,1),(73,1),(127,1),(337,1),(5419,1),(92737,1),(649657,1),(77158673929,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact vrc_prime5419
  · exact vrc_prime92737
  · exact vrc_prime649657
  · exact vrc_prime77158673929

theorem vrc_prime4506937 : Nat.Prime 4506937 := by
  apply FermatIndexClosure.prime_certificate (a:=11) (fuel:=23) (fs:=[(2,3),(3,1),(7,1),(139,1),(193,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

-- OddBinaryPrimeFacts21.lean

theorem vrc_prime18717738334417 : Nat.Prime 18717738334417 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=45) (fs:=[(2,4),(3,2),(11,1),(19,1),(23,1),(131,1),(151,1),(1367,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

-- Local forms of the obstruction and complement lemmas from
-- FiveNoFiveObstruction.lean and FiveNoFiveComplement.lean.

def vrc_Forbidden (q : ℕ) := ∀{n S}, Data n S → ¬q∣n

def vrc_BadIndex (d : ℕ) := ∀{n S}, Data n S → ¬d∣padicValNat 2 n

theorem vrc_block_residue {q : ℕ} (qp : q.Prime) (q2 : q≠2) (r : q%3=2) (ns : outside q) : vrc_Forbidden q :=
  fun D => bad_residue D qp q2 r (outside_actual D ns)

theorem vrc_block_step {p q : ℕ} (pp : p.Prime) (p2 : p≠2) (ns : outside p)
    (qp : q.Prime) (q2 : q≠2) (dv : q∣p+1) (stop : vrc_Forbidden q) : vrc_Forbidden p :=
  fun D pn => stop D (ordinary_successor D pp p2 (outside_actual D ns) pn qp q2 dv)

theorem vrc_badIndex {d q : ℕ} (qp : q.Prime) (q2 : q≠2) (dv : q∣2^d+1)
    (stop : vrc_Forbidden q) : vrc_BadIndex d :=
  fun D dm => stop D (to_n qp q2 ((dv.trans (binary_lift D dm)).trans (seed D)))

theorem vrc_badIndex_divisor {d v : ℕ} (r : v%3=2) (dv : v∣2^d+1) : vrc_BadIndex d :=
  fun D dm => binary_divisor_residue D (dv.trans (binary_lift D dm)) r

theorem vrc_odd_divisor_ne_two_mod_three {n u : ℕ} {S : Finset ℕ} (D : Data n S)
    (un : u ∣ n) (odd : ¬2 ∣ u) (avoid : ∀ b ∈ ([11,17,41,53] : List ℕ), ¬b ∣ u) :
    u % 3 ≠ 2 := by
  intro r
  obtain ⟨p, pp, pu, pr⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 u r
  have p2 : p ≠ 2 := fun eq => odd (eq ▸ pu)
  have ps : p ∉ S := by
    intro pm
    have cases : p = 11 ∨ p = 17 ∨ p = 41 ∨ p = 53 ∨ p = 19 ∨ p = 79 := by
      rcases D.shape with h|h <;> rw [h] at pm <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at pm <;> tauto
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
    · exact avoid 11 (by decide) pu
    · exact avoid 17 (by decide) pu
    · exact avoid 41 (by decide) pu
    · exact avoid 53 (by decide) pu
    · contradiction
    · contradiction
  exact bad_residue D pp p2 pr ps (pu.trans un)

/-- A composite divisor of an ordinary shift can disqualify its parent
without factoring that divisor. -/
theorem vrc_block_complement {p u : ℕ} (pp : p.Prime) (p2 : p ≠ 2) (out : outside p)
    (hit : u ∣ p + 1) (odd : ¬2 ∣ u) (bad : u % 3 = 2)
    (avoid : ∀ b ∈ ([11,17,41,53] : List ℕ), ¬b ∣ u) : vrc_Forbidden p := by
  intro n S D pn
  have pm := Nat.mem_primeFactors.mpr ⟨pp,pn,D.perfect.2.ne'⟩
  have sh := shift D pm
  rw [simple D pp p2 pn (outside_actual D out), pow_one, Nat.add_comm 1] at sh
  have cop := Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp (fun he => odd (even_iff_two_dvd.mp he)))
  exact vrc_odd_divisor_ne_two_mod_three D (cop.dvd_of_dvd_mul_left (hit.trans sh)) odd avoid bad

-- Tulipa53Complete.tul_small at 31, with the Lucas certificate above.
theorem vrc_index31 (D : Data n S) : ¬31 ∣ padicValNat 2 n := by
  intro dv
  have restricted := arn_restrict (arn_start D) dv
  obtain ⟨_, split, _⟩ := arn_branch D restricted (by decide) (by decide)
    (show (arnU 31).Prime from vrc_prime715827883)
  omega

-- FiveNoFiveComplementIndices.lean.

theorem vrc_index37 : vrc_BadIndex 37 := by
  apply vrc_badIndex (q := 25781083) vrc_prime25781083 (by decide) (power_div (fuel := 6) (by decide) (by decide) (by decide +kernel))
  apply vrc_block_complement (u := 6445271) vrc_prime25781083 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide +kernel

theorem vrc_index43 : vrc_BadIndex 43 := by
  apply vrc_badIndex (q := 2932031007403) vrc_prime2932031007403 (by decide) (power_div (fuel := 6) (by decide) (by decide) (by decide +kernel))
  apply vrc_block_complement (u := 733007751851) vrc_prime2932031007403 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide +kernel

theorem vrc_index61 : vrc_BadIndex 61 := by
  apply vrc_badIndex (q := 768614336404564651) vrc_prime768614336404564651 (by decide) (power_div (fuel := 6) (by decide) (by decide) (by decide +kernel))
  apply vrc_block_complement (u := 192153584101141163) vrc_prime768614336404564651 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide +kernel

theorem vrc_index67 : vrc_BadIndex 67 := by
  apply vrc_badIndex (q := 7327657) vrc_prime7327657 (by decide) (power_div (fuel := 7) (by decide) (by decide) (by decide +kernel))
  apply vrc_block_step vrc_prime7327657 (by decide) (by decide) vrc_prime281833 (by decide) (by decide +kernel)
  apply vrc_block_complement (u := 3437) vrc_prime281833 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide +kernel

theorem vrc_index79 : vrc_BadIndex 79 := by
  apply vrc_badIndex (q := 201487636602438195784363) vrc_prime201487636602438195784363 (by decide) (power_div (fuel := 7) (by decide) (by decide) (by decide +kernel))
  apply vrc_block_complement (u := 50371909150609548946091) vrc_prime201487636602438195784363 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide +kernel

-- FiveNoFiveStops1.lean, FiveNoFiveStops2.lean and FiveNoFiveIndices2.lean.

theorem vrc_stop5 : vrc_Forbidden 5 := vrc_block_residue (by norm_num1) (by decide) (by decide) (by decide)

theorem vrc_stop439 : vrc_Forbidden 439 := vrc_block_step (by norm_num1) (by decide) (by decide) (by norm_num1) (by decide) (by decide) vrc_stop5

theorem vrc_stop877 : vrc_Forbidden 877 := vrc_block_step (by norm_num1) (by decide) (by decide) (by norm_num1) (by decide) (by decide) vrc_stop439

theorem vrc_stop1753 : vrc_Forbidden 1753 := vrc_block_step (by norm_num1) (by decide) (by decide) (by norm_num1) (by decide) (by decide) vrc_stop877

theorem vrc_index73 : vrc_BadIndex 73 := vrc_badIndex (q := 1753) (by norm_num1) (by decide) (power_div (fuel:=7) (by decide) (by decide) (by decide +kernel)) vrc_stop1753

-- FiveNoFiveIndices1.lean.

theorem vrc_index97 : vrc_BadIndex 97 := vrc_badIndex_divisor (v:=971) (by decide) (power_div (fuel:=7) (by decide) (by decide) (by decide +kernel))

theorem vrc_index103 : vrc_BadIndex 103 := vrc_badIndex_divisor (v:=415141630193) (by decide) (power_div (fuel:=7) (by decide) (by decide) (by decide +kernel))

-- FiveNoFiveComplementIndices.lean.

theorem vrc_index109 : vrc_BadIndex 109 := by
  apply vrc_badIndex (q := 104124649) vrc_prime104124649 (by decide) (power_div (fuel := 7) (by decide) (by decide) (by decide +kernel))
  apply vrc_block_complement (u := 5) vrc_prime104124649 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide +kernel

theorem vrc_index127 : vrc_BadIndex 127 := by
  apply vrc_badIndex (q := 56713727820156410577229101238628035243) vrc_lucas127 (by decide) (power_div (fuel := 7) (by decide) (by decide) (by decide +kernel))
  apply vrc_block_complement (u := 251) vrc_lucas127 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide +kernel

theorem vrc_index139 : vrc_BadIndex 139 := by
  apply vrc_badIndex (q := 4506937) vrc_prime4506937 (by decide) (power_div (fuel := 8) (by decide) (by decide) (by decide +kernel))
  apply vrc_block_complement (u := 132557) vrc_prime4506937 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide +kernel

-- FiveNoFiveSmallIndices.lean.

theorem vrc_index151 : vrc_BadIndex 151 := by
  apply vrc_badIndex (q := 18717738334417) vrc_prime18717738334417 (by decide) (power_div (fuel := 8) (by decide) (by decide) (by decide +kernel))
  apply vrc_block_complement (u := 2351) vrc_prime18717738334417 (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide +kernel

-- FiveNoFiveIndices1.lean.

theorem vrc_index157 : vrc_BadIndex 157 := vrc_badIndex_divisor (v:=17751783757817897) (by decide) (power_div (fuel:=8) (by decide) (by decide) (by decide +kernel))

/-- No prime divisor of the binary exponent in the residue class 1 modulo 6
lies between 31 and 157 inclusive. -/
theorem vrc_base_lower (D : Data n S) {p : ℕ} (pr : p.Prime)
    (div : p ∣ padicValNat 2 n) (low : 31 ≤ p) (res : p % 6 = 1) : 163 ≤ p := by
  by_contra! upper
  have cases :
      p = 31 ∨ p = 37 ∨ p = 43 ∨ p = 49 ∨ p = 55 ∨ p = 61 ∨
      p = 67 ∨ p = 73 ∨ p = 79 ∨ p = 85 ∨ p = 91 ∨ p = 97 ∨
      p = 103 ∨ p = 109 ∨ p = 115 ∨ p = 121 ∨ p = 127 ∨ p = 133 ∨
      p = 139 ∨ p = 145 ∨ p = 151 ∨ p = 157 := by omega
  rcases cases with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · exact vrc_index31 D div
  · exact vrc_index37 D div
  · exact vrc_index43 D div
  · exact (show ¬Nat.Prime 49 by norm_num) pr
  · exact (show ¬Nat.Prime 55 by norm_num) pr
  · exact vrc_index61 D div
  · exact vrc_index67 D div
  · exact vrc_index73 D div
  · exact vrc_index79 D div
  · exact (show ¬Nat.Prime 85 by norm_num) pr
  · exact (show ¬Nat.Prime 91 by norm_num) pr
  · exact vrc_index97 D div
  · exact vrc_index103 D div
  · exact vrc_index109 D div
  · exact (show ¬Nat.Prime 115 by norm_num) pr
  · exact (show ¬Nat.Prime 121 by norm_num) pr
  · exact vrc_index127 D div
  · exact (show ¬Nat.Prime 133 by norm_num) pr
  · exact vrc_index139 D div
  · exact (show ¬Nat.Prime 145 by norm_num) pr
  · exact vrc_index151 D div
  · exact vrc_index157 D div

#print axioms vrc_prime715827883
#print axioms vrc_prime116131
#print axioms vrc_prime25781083
#print axioms vrc_prime5419
#print axioms vrc_prime2932031007403
#print axioms vrc_prime768614336404564651
#print axioms vrc_prime7327657
#print axioms vrc_prime11743
#print axioms vrc_prime281833
#print axioms vrc_prime8191
#print axioms vrc_prime121369
#print axioms vrc_prime22366891
#print axioms vrc_prime201487636602438195784363
#print axioms vrc_prime174763
#print axioms vrc_prime104124649
#print axioms vrc_prime92737
#print axioms vrc_prime649657
#print axioms vrc_prime699053
#print axioms vrc_prime77158673929
#print axioms vrc_lucas127
#print axioms vrc_prime4506937
#print axioms vrc_prime18717738334417
#print axioms vrc_block_residue
#print axioms vrc_block_step
#print axioms vrc_badIndex
#print axioms vrc_badIndex_divisor
#print axioms vrc_odd_divisor_ne_two_mod_three
#print axioms vrc_block_complement
#print axioms vrc_index31
#print axioms vrc_index37
#print axioms vrc_index43
#print axioms vrc_index61
#print axioms vrc_index67
#print axioms vrc_index79
#print axioms vrc_stop5
#print axioms vrc_stop439
#print axioms vrc_stop877
#print axioms vrc_stop1753
#print axioms vrc_index73
#print axioms vrc_index97
#print axioms vrc_index103
#print axioms vrc_index109
#print axioms vrc_index127
#print axioms vrc_index139
#print axioms vrc_index151
#print axioms vrc_index157
#print axioms vrc_base_lower

end FiveSeedForest
