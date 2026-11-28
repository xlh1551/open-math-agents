import UnitaryCheckedBase
import Mathlib.Tactic.NormNum.Prime
namespace UnitaryFourthFree.Interval
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
def oldSet : Finset ℕ := ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ)
def newSet : List ℕ := [601,653,683,751,811,821,967,977,983,991,1009]
def oldList : List ℕ := [421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013]
def digitOK (q : ℕ) : Bool := decide (q ∈ oldList) || decide (q ∈ newSet) || decide (¬q.Prime) || decide (1013 < q)
def row (k : ℕ) : Bool := (List.range 32).all fun i => digitOK (421+32*k+i)
theorem row_0 : row 0 = true := by decide +kernel
theorem row_1 : row 1 = true := by decide +kernel
theorem row_2 : row 2 = true := by decide +kernel
theorem row_3 : row 3 = true := by decide +kernel
theorem row_4 : row 4 = true := by decide +kernel
theorem row_5 : row 5 = true := by decide +kernel
theorem row_6 : row 6 = true := by decide +kernel
theorem row_7 : row 7 = true := by decide +kernel
theorem row_8 : row 8 = true := by decide +kernel
theorem row_9 : row 9 = true := by decide +kernel
theorem row_10 : row 10 = true := by decide +kernel
theorem row_11 : row 11 = true := by decide +kernel
theorem row_12 : row 12 = true := by decide +kernel
theorem row_13 : row 13 = true := by decide +kernel
theorem row_14 : row 14 = true := by decide +kernel
theorem row_15 : row 15 = true := by decide +kernel
theorem row_16 : row 16 = true := by decide +kernel
theorem row_17 : row 17 = true := by decide +kernel
theorem row_18 : row 18 = true := by decide +kernel
theorem classification {q : ℕ} (hp : q.Prime) (hq : 420 < q) (hu : q ≤ 1013) : q ∈ oldSet ∨ q ∈ newSet := by
  let k := (q-421)/32
  have hk : k ≤ 18 := by dsimp [k]; omega
  have hh : ∀ u : ℕ, u ≤ 18 → row u = true := by
    intro u hu
    interval_cases u
    · exact row_0
    · exact row_1
    · exact row_2
    · exact row_3
    · exact row_4
    · exact row_5
    · exact row_6
    · exact row_7
    · exact row_8
    · exact row_9
    · exact row_10
    · exact row_11
    · exact row_12
    · exact row_13
    · exact row_14
    · exact row_15
    · exact row_16
    · exact row_17
    · exact row_18
  have h := List.all_eq_true.mp (hh k hk) ((q-421)%32) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have e : 421+32*k+(q-421)%32=q := by dsimp [k]; omega
  change digitOK (421+32*k+(q-421)%32) = true at h
  rw [e] at h
  simp only [digitOK,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with ((h|h)|h)|h
  · have eq : oldList.toFinset = oldSet := by decide +kernel
    exact Or.inl (eq ▸ List.mem_toFinset.mpr h)
  · exact Or.inr h
  · exact (h hp).elim
  · omega

theorem smallPrime {q : ℕ} (hp : q.Prime) (a : q≠2) (b : q≠3) (c : q≠5) : 7 ≤ q := by
  by_contra! h
  interval_cases q <;> norm_num at *

theorem nextPrime {q : ℕ} (hp : q.Prime) (a : 1013 < q) : 1019 ≤ q := by
  by_contra! h
  interval_cases q <;> norm_num at *
end UnitaryFourthFree.Interval
