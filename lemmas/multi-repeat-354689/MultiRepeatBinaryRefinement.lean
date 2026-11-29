import MultiRepeatProgressions
namespace MultiRepeat

/-- Start the simultaneous tower at 2^68+1. Its two seed primes have
different exact-order towers even when 17 only divides the exponent once. -/
theorem binary_two_valuations {a : ℕ} (ha : a%8=4) (dvd17 : 17∣a) :
    padicValNat 17 a+padicValNat 354689 a+1 ≤ (oddTwos (2^a+1)).card := by
  have dv : 68∣a := (by decide : Nat.Coprime 4 17).mul_dvd_of_dvd_of_dvd (by omega) dvd17
  obtain ⟨v,eq⟩ := dv
  have ov : Odd v := Nat.odd_iff.mpr (by omega)
  have vp : 0<v := by have := Nat.odd_iff.mp ov;omega
  let X := (2:ℕ)^68
  let B := oddTwos (X+1)
  let W : Finset ℕ := {17,354689}
  have incl : W⊆B := by
    intro z zm
    change z∈oddTwos (X+1)
    simp only [W,Finset.mem_insert,Finset.mem_singleton] at zm
    rcases zm with rfl|rfl <;>
      apply Finset.mem_filter.mpr <;> refine ⟨Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by norm_num,by decide,Nat.succ_ne_zero _⟩⟩,by decide⟩
  have count := tower_budget (x:=X) (by decide) ov
  change B.card + ∑p∈B,v.factorization p ≤ _ at count
  have weakened := (Nat.add_le_add (Finset.card_le_card incl) (Finset.sum_le_sum_of_subset_of_nonneg
    (f:=fun p => v.factorization p) incl (fun p _ _ => Nat.zero_le _))).trans count
  have vc : W.card=2 := by decide
  rw [vc] at weakened
  simp only [W,Finset.sum_insert (by decide : 17∉({354689}:Finset ℕ)),Finset.sum_singleton] at weakened
  have lift : X^v=2^a := by change (2^68)^v=2^a;rw [←pow_mul,←eq]
  rw [lift] at weakened
  have f17 : a.factorization 17=1+v.factorization 17 := by
    rw [eq,Nat.factorization_mul (by decide) vp.ne',Finsupp.add_apply]
    congr 1
    rw [show (68:ℕ)=4*17 by decide,Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬17∣4),(by norm_num : Nat.Prime 17).factorization_self,zero_add]
  have f354 : a.factorization 354689=v.factorization 354689 := by
    rw [eq,Nat.factorization_mul (by decide) vp.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬354689∣68),zero_add]
  rw [←Nat.factorization_def _ (by norm_num : Nat.Prime 17),←Nat.factorization_def _ (by norm_num : Nat.Prime 354689),f17,f354]
  omega

theorem strengthened_count {n s u : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (ev : ∀q∈n.primeFactors, q%3=2 → n.factorization q%2=0)
    (bin : padicValNat 2 n%8=4) (d17 : 17∣padicValNat 2 n) (mem : 354689∈n.primeFactors)
    (hu : Odd u) (ex : n.factorization 354689=2^s*u) :
    let a := padicValNat 2 n
    padicValNat 17 a + padicValNat 354689 a + 1 + (listed s).card ≤ (S.filter (fun q => q%3=2)).card := by
  exact (Nat.add_le_add_right (binary_two_valuations bin d17) _).trans (separated_count h hS ev bin mem hu ex)

#print axioms binary_two_valuations
#print axioms strengthened_count
end MultiRepeat
