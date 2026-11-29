import FiveUniqueBudget
namespace FiveNoFive
open Finset
theorem minimum_exponents53 {n : ℕ} {S : Finset ℕ} (D : Data n S) (shape : S={11,17,19,53,79}) (h13 : 13∣n) :
    ∀p∈S,minimumExponent p≤n.factorization p := by
  intro p pm
  have pos := ((D.repeated p).mp pm).1.factorization_pos_of_dvd D.perfect.2.ne' (Nat.dvd_of_mem_primeFactors (mem_of_repeated D pm))
  have entry := pm
  rw [shape] at entry
  simp only [mem_insert,mem_singleton] at entry
  rcases entry with rfl|rfl|rfl|rfl|rfl
  · exact ((by norm_num1 : Nat.Prime 11).pow_dvd_iff_le_factorization D.perfect.2.ne').mp ((D.repeated 11).mp pm).2.2
  · exact (show 8≤512 by decide).trans (Nat.le_of_dvd pos (exp17_512 D h13 pm))
  · exact (show 8≤256 by decide).trans (Nat.le_of_dvd pos (exp19 D pm))
  · exact (show 8≤32 by decide).trans (Nat.le_of_dvd pos (exp53 D pm))
  · exact (show 8≤256 by decide).trans (Nat.le_of_dvd pos (exp79 D pm))

theorem supplier53_mass {n t : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (e11 : n.factorization 11=2) (shape : S={11,17,19,53,79})
    {s : List ℕ} (set : S=s.toFinset) (tp : 2≤t) (cs : List Cell)
    (ok : cs.all (Cell.valid s)=true) (cover : small (ordinary n S) t⊆(cs.flatMap Cell.entries).toFinset)
    (K : Finset ℕ) (known : ∀k∈K,k≠0 ∧ (2*k≤t+1 ∨ 2*k-1∉ordinary n S) ∧ k.primeFactors⊆baseOnly S)
    {delta : ℚ} (cap : 2*((((lowEntries cs).length+2:ℕ):ℚ)/t+terminalRatio t*(geomTotal (baseOnly S)-reciprocal K))≤delta)
    (numeric : (1+1/(2:ℚ)^25)*repeatCeiling S minimumExponent*cellProduct cs<2*(1-delta)) : False := by
  let P := ordinary n S
  have bounds := grouped_bounds D set cs ok (small P t) (filter_subset ..) cover
  have evenShift (p : ℕ) (pm : p∈P) : 2∣p+1 := by
    obtain ⟨mem,p2,_⟩ := Finset.mem_filter.mp pm
    exact even_iff_two_dvd.mp ((Nat.prime_of_mem_primeFactors mem).odd_of_ne_two p2).add_one
  have sub : smallTerminals P (baseOnly S) t ⊆ (lowEntries cs).toFinset := by
    intro p pm
    obtain ⟨lp,base⟩ := mem_filter.mp pm
    have full : p∈smallTerminals P (insert 2 S) t := mem_filter.mpr ⟨lp,base.trans (erase_subset ..)⟩
    have nd : ¬11∣p+1 := fun dv => (mem_erase.mp (base (Nat.mem_primeFactors.mpr
      ⟨by norm_num1,dv,Nat.succ_ne_zero p⟩))).1 rfl
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_toFinset.mp (actual_terminal_cover D set cs ok cover full),?_⟩
    simpa only [Bool.not_eq_true',beq_eq_false_iff_ne] using (fun eq => nd (Nat.dvd_of_mod_eq_zero eq) : (p+1)%11≠0)
  have ct := (card_le_card sub).trans (List.toFinset_card_le ..)
  have high := exceptional_reciprocal (actual_forest D) 11 evenShift tp K known ct (two_eleven_shifts D big h13 e11)
  exact bound_from_mass D big minimumExponent (minimum_exponents53 D shape h13) (high.trans cap) bounds.2 numeric
end FiveNoFive
