import FermatExponentialBudget

open Polynomial
namespace FermatSquarefree

/-- Each nontrivial prime-power period occurs as the exact order of two at a prime. -/
theorem prime_power_period {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∃ q : ℕ, q.Prime ∧ orderOf (2 : ZMod q) = p^(k+1) := by
  let v := ((cyclotomic (p^(k+1)) ℤ).eval (2:ℤ)).natAbs
  have large := sub_one_lt_natAbs_cyclotomic_eval (q:=2) (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k)) (by decide)
  obtain ⟨q,hq,dv⟩ := Nat.exists_prime_and_dvd (n:=v) (by change 1<v at large; omega)
  have root : (cyclotomic (p^(k+1)) (ZMod q)).IsRoot (2:ZMod q) := by
    simpa only [map_cyclotomic_int, Nat.cast_ofNat] using
      OddFiveSeeds.root_of_eval_prime (b:=2) (cyclotomic (p^(k+1)) ℤ) dv
  have diff : q ≠ p := by
    rintro rfl
    let : Fact q.Prime := ⟨hq⟩
    rw [IsRoot,cyclotomic_prime_pow_eq_geom_sum hq,eval_finsetSum] at root
    simp only [eval_pow,eval_X,ZMod.pow_card_pow] at root
    have eq := geom_sum_mul (2:ZMod q) q
    rw [root,zero_mul,ZMod.pow_card] at eq
    norm_num at eq
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero ((p^(k+1) : ℕ) : ZMod q) := ⟨fun zero => diff
    ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow ((ZMod.natCast_eq_zero_iff _ _).mp zero)))⟩
  exact ⟨q,hq,(isRoot_cyclotomic_iff.mp root).eq_orderOf.symm⟩

/-- Counting prime factors with multiplicity in r gives a lower bound on the
number of distinct prime factors of its Mersenne number. -/
theorem factor_count_mersenne {r : ℕ} (hr : 0<r) :
    ∑ p ∈ r.primeFactors, r.factorization p ≤ (2^r-1).primeFactors.card := by
  classical
  let A := r.primeFactors.sigma (fun p => Finset.range (r.factorization p))
  have pick (i : Σ _ : ℕ, ℕ) (mem : i∈A) :
      ∃ q∈(2^r-1).primeFactors, orderOf (2:ZMod q)=i.1^(i.2+1) := by
    obtain ⟨mp,mk⟩ := Finset.mem_sigma.mp mem
    have hp := Nat.prime_of_mem_primeFactors mp
    have kle := Finset.mem_range.mp mk
    obtain ⟨q,hq,ord⟩ := prime_power_period hp i.2
    have dvd : i.1^(i.2+1)∣r := (hp.pow_dvd_iff_le_factorization hr.ne').mpr kle
    have eq : (2:ZMod q)^r=1 := orderOf_dvd_iff_pow_eq_one.mp (ord ▸ dvd)
    have qr : q∣2^r-1 := by
      rw [←ZMod.natCast_eq_zero_iff,Nat.cast_sub (Nat.two_pow_pos r)]
      push_cast
      exact sub_eq_zero.mpr eq
    have big : 1<2^r := one_lt_pow₀ (by decide) hr.ne'
    exact ⟨q,Nat.mem_primeFactors.mpr ⟨hq,qr,by omega⟩,ord⟩
  let f (i : Σ _ : ℕ, ℕ) := if h : i∈A then (pick i h).choose else 0
  have spec (i : Σ _ : ℕ, ℕ) (mem : i∈A) :
      f i∈(2^r-1).primeFactors ∧ orderOf (2:ZMod (f i))=i.1^(i.2+1) := by
    rw [show f i = (pick i mem).choose from dif_pos mem]
    exact (pick i mem).choose_spec
  have card : A.card ≤ (2^r-1).primeFactors.card := by
    apply Finset.card_le_card_of_injOn f (fun i hi => (spec i hi).1)
    rintro ⟨p,k⟩ hm ⟨s,j⟩ hn same
    have u := (spec _ hm).2
    have w := (spec _ hn).2
    rw [same] at u
    have eq : p^(k+1)=s^(j+1) := u.symm.trans w
    have pp := Nat.prime_of_mem_primeFactors (Finset.mem_sigma.mp hm).1
    have sp := Nat.prime_of_mem_primeFactors (Finset.mem_sigma.mp hn).1
    have ps : p∣s^(j+1) := eq ▸ dvd_pow_self p (Nat.succ_ne_zero k)
    have samep : p=s := (Nat.prime_dvd_prime_iff_eq pp sp).mp (pp.dvd_of_dvd_pow ps)
    subst s
    have samek := (pow_right_inj₀ pp.pos pp.ne_one).mp eq
    simp only [Nat.add_right_cancel_iff] at samek
    subst j
    rfl
  simpa [A,Finset.card_sigma] using card

theorem index_factor_budget {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n)
    (fp : (2^(2^((padicValNat 2 n).factorization 2))+1).Prime) :
    let r := (padicValNat 2 n).factorization 2
    2^(∑ p ∈ r.primeFactors, r.factorization p) ≤ n.factorization 5 := by
  dsimp only
  have odd := (EvenFiveCompanion.prime_index_filter h hs four fp).1
  have pos : 0 < (padicValNat 2 n).factorization 2 := by
    by_contra! no
    exact odd (by rw [Nat.eq_zero_of_le_zero no]; simp)
  exact (Nat.pow_le_pow_right (by decide : 0<2) (factor_count_mersenne pos)).trans (prime_core_budget h hs four fp)

#print axioms prime_power_period
#print axioms factor_count_mersenne
#print axioms index_factor_budget
end FermatSquarefree
