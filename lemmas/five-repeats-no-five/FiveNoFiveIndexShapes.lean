import FiveNoFiveMiddleIndices
namespace FiveNoFive
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

private def coveredMiddle (i : ℕ) : Bool :=
  let d := 6*(i+257)+1
  d==1777 || excludedIndices.contains d || middleIndices.contains d ||
    [5,7,11,13,17,19,23,29,31,37,41,43].any
      (fun q => decide (1<q ∧ q<d ∧ q∣d))

/-- All prime divisors through 1986 have been decided except 7 and 1777. -/
theorem middle_prime_index {n p : ℕ} {S : Finset ℕ} (D : Data n S)
    (pp : p.Prime) (pa : p∣padicValNat 2 n) (small : p<1987) : p=7 ∨ p=1777 := by
  by_cases lo : p<1543
  · exact Or.inl (small_prime_index D pp pa lo)
  have tab : (List.range 74).all coveredMiddle = true := by decide +kernel
  have res := index_one_mod_six D pp pa
  have off : p/6-257<74 := by omega
  have eq : 6*(p/6-257+257)+1=p := by omega
  have hit := List.all_eq_true.mp tab (p/6-257) (List.mem_range.mpr off)
  simp only [coveredMiddle,eq,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hit
  rcases hit with ((eq|old)|more)|comp
  · exact Or.inr eq
  · exact (checked_indices p old D pa).elim
  · exact (excluded_middle_indices p more D pa).elim
  · obtain ⟨q,_,h⟩ := List.any_eq_true.mp comp
    obtain ⟨gt,lt,dv⟩ := of_decide_eq_true h
    rcases (Nat.dvd_prime pp).mp dv with e|e <;> omega

private theorem big_cofactor_prime {n k : ℕ} {S : Finset ℕ} (D : Data n S)
    (large : 1<k) (div : k∣padicValNat 2 n) (seven : ¬7∣k) : 1777≤k.minFac := by
  by_contra! lt
  have pm := Nat.minFac_prime (show k≠1 by omega)
  have pd := Nat.minFac_dvd k
  rcases middle_prime_index D pm (pd.trans div) (by omega) with eq|eq
  · exact seven (eq ▸ pd)
  · omega

/-- Below the square of the first unresolved larger prime, a composite exponent
    must be exactly seven times a single prime. -/
theorem binary_exponent_shapes {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (small : padicValNat 2 n <3157729) :
    (padicValNat 2 n).Prime ∨ ∃p, p.Prime ∧ 1777≤p ∧ padicValNat 2 n=7*p := by
  let a := padicValNat 2 n
  change 25≤a at big
  change a<3157729 at small
  have core (k : ℕ) (large : 1<k) (div : k∣a) (seven : ¬7∣k) : k.Prime ∧ 1777≤k := by
    have lo := big_cofactor_prime D large div seven
    have pk : 0<k := by omega
    refine ⟨?_,lo.trans (Nat.minFac_le pk)⟩
    by_contra np
    have sq := Nat.minFac_sq_le_self pk np
    have top := Nat.le_of_dvd (by omega : 0<a) div
    have lb := Nat.pow_le_pow_left lo 2
    omega
  by_cases seven : 7∣a
  · obtain ⟨k,eq⟩ := seven
    have div : k∣a := eq ▸ dvd_mul_left _ _
    have ne : ¬7∣k := fun s => additionalIndex49 D (show 49∣a from eq ▸ Nat.mul_dvd_mul_left 7 s)
    have h := core k (by omega) div ne
    exact Or.inr ⟨k,h.1,h.2,eq⟩
  · exact Or.inl (core a (by omega) dvd_rfl seven).1

theorem first_open_exponent {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (small : padicValNat 2 n<1987) : padicValNat 2 n=1777 := by
  rcases binary_exponent_shapes D big (by omega) with pp|⟨p,_,lo,eq⟩
  · rcases middle_prime_index D pp dvd_rfl small with eq|eq <;> omega
  · omega

theorem exceptional_index_gap_refined {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (idx : 1987∣padicValNat 2 n) : padicValNat 2 n=1987 ∨ 3530899≤padicValNat 2 n := by
  obtain ⟨k,eq⟩ := idx
  by_cases unit : k=1
  · exact Or.inl (by simpa only [unit,mul_one] using eq)
  have res := D.residue
  have pos : 0<k := by omega
  have div : k∣padicValNat 2 n := eq ▸ dvd_mul_left _ _
  have seven : ¬7∣k := fun sk => exclusive_binary_indices D ⟨sk.trans div,eq ▸ dvd_mul_right _ _⟩
  have low := (big_cofactor_prime D (show 1<k by omega) div seven).trans (Nat.minFac_le pos)
  exact Or.inr (eq ▸ Nat.mul_le_mul_left 1987 low)

end FiveNoFive
#print axioms FiveNoFive.binary_exponent_shapes
#print axioms FiveNoFive.exceptional_index_gap_refined
