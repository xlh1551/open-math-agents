import FermatForestBudget

namespace FermatSuccessor
open EvenFiveSource

private theorem triangular (S : Finset ℕ) : S.card*(S.card+1)≤2*∑ a∈S,(a+1) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · simp
    let b := S.max' ne
    have bm : b∈S := Finset.max'_mem _ _
    let T := S.erase b
    have sub : T⊆Finset.range b := by
      intro i hi
      obtain ⟨diff,mem⟩ := Finset.mem_erase.mp hi
      exact Finset.mem_range.mpr (lt_of_le_of_ne (Finset.le_max' _ _ mem) diff)
    have card := Finset.card_le_card sub
    rw [Finset.card_range] at card
    have bound := ih T (Finset.erase_ssubset bm)
    have count := Finset.card_erase_add_one bm
    change T.card+1=S.card at count
    have sum := Finset.sum_erase_add S (fun a => a+1) bm
    change (∑ a∈T,(a+1))+(b+1) = ∑ a∈S,(a+1) at sum
    nlinarith only [card,bound,count,sum,congrArg (fun t : ℕ => t*(t+1)) count]

/-- The exponent of a prime of the form 2·5^a−1 is 0 or 4 modulo 6:
three disposes of odd a and seven disposes of a congruent to 2 modulo 6. -/
theorem pure_weight_residue {s a : ℕ} (sp : s.Prime) (pure : s+1=2*5^a) :
    4≤a ∧ (a%6=0 ∨ a%6=4) := by
  have ap : 0<a := by by_contra! no; rw [Nat.eq_zero_of_le_zero no,pow_zero] at pure;have := sp.two_le;omega
  have ge := Nat.le_self_pow ap.ne' 5
  have ev : Even a := by
    by_contra no
    obtain ⟨k,ak⟩ := Nat.not_even_iff_odd.mp no
    have z := ((show 5^2 ≡ 1 [MOD 3] by decide).pow k).mul_right 5
    rw [ak,pow_succ,pow_mul] at pure
    simp only [one_pow,one_mul,Nat.ModEq] at z
    have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_three sp).mp (by omega)
    omega
  have exc : a%6≠2 := by
    intro r
    let k := a/6
    have id : a=6*k+2 := by dsimp [k];omega
    have z := ((by decide : 5^6 ≡ 1 [MOD 7]).pow k).mul_right (5^2)
    have res : 5^a%7=4 := by
      rw [id,pow_add,pow_mul]
      simpa only [one_pow,one_mul,Nat.ModEq,show (5:ℕ)^2%7=4 by decide] using z

    have dv : 7∣s := by omega
    have same := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) sp).mp dv
    omega
  have even := Nat.even_iff.mp ev
  omega

/-- The total number of all light pure-five leaves, even those outside both
initial values, has a quadratic cost in the five-exponent. -/
theorem pure_leaf_budget {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n) :
    let T := (pureLeaves n).card
    3*(T*(T+1))≤2*n.factorization 5 := by
  classical
  let S := pureLeaves n
  let w (p : ℕ) := (p+1).factorization 5
  let f (p : ℕ) := w p/3-1
  have spec {p : ℕ} (mem : p∈S) : 4≤w p ∧ (w p%6=0 ∨ w p%6=4) := by
    obtain ⟨sm,eq⟩ := Finset.mem_filter.mp mem
    apply pure_weight_residue _ eq
    exact Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp sm).1)
  have inj : Set.InjOn f S := by
    intro p pm q qm eq
    have one := spec pm
    have two := spec qm
    change w p/3-1=w q/3-1 at eq
    have same : w p=w q := by omega
    have l := (Finset.mem_filter.mp pm).2
    have r := (Finset.mem_filter.mp qm).2
    change p+1=2*5^(w p) at l
    change q+1=2*5^(w q) at r
    rw [same] at l;omega
  have tri := triangular (S.image f)
  rw [Finset.card_image_of_injOn inj,Finset.sum_image inj] at tri
  have weight : 3*(∑ p∈S,(f p+1))≤∑ p∈S,w p := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p pm
    have := (spec pm).1
    dsimp [f];omega
  have budget := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun p => p+1=2*5^w p) (simple n))
    (fun _ _ _ => Nat.zero_le _) : (∑ p∈S,w p)≤ ∑ p∈simple n,w p)
  have total : (∑ p∈simple n,w p)=n.factorization 5 := five_accounting h hs four
  change 3*(S.card*(S.card+1))≤2*n.factorization 5
  omega

end FermatSuccessor
