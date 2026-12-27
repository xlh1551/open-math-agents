import AgeratumPrimes

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

theorem agr_crt_interval (U : Finset ℕ) (b : ℕ → ℕ) (R : ℕ)
    (prime : ∀ p ∈ U, p.Prime) :
    ∃ A : ℕ, R < A ∧ A ≤ R + (∏ p ∈ U, p) ∧
      ∀ p ∈ U, A ≡ b p [MOD p] := by
  let r := R + 1
  let shifted : ℕ → ℕ := fun p ↦ b p + p - r % p
  have nonzero : ∀ p ∈ U, (fun p : ℕ ↦ p) p ≠ 0 :=
    fun p hp ↦ (prime p hp).ne_zero
  have pairwise : Set.Pairwise (U : Set ℕ) (Function.onFun Nat.Coprime fun p : ℕ ↦ p) :=
    fun p hp q hq ne ↦ (Nat.coprime_primes (prime p hp) (prime q hq)).2 ne
  let c := Nat.chineseRemainderOfFinset shifted (fun p ↦ p) U nonzero pairwise
  have hlt : c.val < ∏ p ∈ U, p :=
    Nat.chineseRemainderOfFinset_lt_prod _ _ nonzero pairwise
  refine ⟨c.val + r, ?_, ?_, ?_⟩
  · dsimp only [r]
    omega
  · dsimp only [r]
    omega
  · intro p hp
    have room : r % p ≤ b p + p :=
      (Nat.mod_lt _ (prime p hp).pos).le.trans (Nat.le_add_left _ _)
    have hshift := (c.property p hp).add (Nat.mod_modEq r p).symm
    change c.val + r ≡ (b p + p - r % p) + r % p [MOD p] at hshift
    rw [Nat.sub_add_cancel room] at hshift
    exact hshift.trans (Nat.add_modulus_modEq_iff.mpr (Nat.ModEq.refl _))

theorem agr_crt {x : ℕ} {S T : Finset ℕ} (a : ℕ → ℕ)
    (count : S.card ≤ T.card) (fresh : ∀ p ∈ T, p.Prime ∧ x < p ∧ p ≤ x^2) :
    ∃ A : ℕ, x^2 < A ∧ A ≤ x^2 + primorial x * (x^2)^S.card ∧
      (∀ p ≤ x, p.Prime → A ≡ a p [MOD p]) ∧ (∀ n ∈ S, ¬(A+n).Prime) := by
  classical
  have size : Fintype.card S ≤ Fintype.card T := by simpa only [Fintype.card_coe] using count
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  let q : S ↪ ℕ := e.trans (Function.Embedding.subtype (· ∈ T))
  have hq (n : S) : (q n).Prime ∧ x < q n ∧ q n ≤ x^2 :=
    fresh (q n) (e n).property
  let V : Finset ℕ := Finset.univ.map q
  have hV (p : ℕ) (hp : p ∈ V) : p.Prime ∧ x < p ∧ p ≤ x^2 := by
    obtain ⟨n, _, rfl⟩ := Finset.mem_map.mp hp
    exact hq n
  have hcard : V.card = S.card := by
    change ((Finset.univ : Finset S).map q).card = S.card
    rw [Finset.card_map, Finset.card_univ, Fintype.card_coe]
  have hdisj : Disjoint x.primesLE V := by
    rw [Finset.disjoint_left]
    intro p hp hv
    exact (not_lt_of_ge (Nat.le_of_mem_primesLE hp)) (hV p hv).2.1
  let b (p : ℕ) : ℕ := if h : ∃ n : S, q n = p then p - ((Classical.choose h : S) : ℕ) % p else a p
  have small (p : ℕ) (hp : p ≤ x) : b p = a p := by
    have hnot : ¬ ∃ n : S, q n = p := by
      rintro ⟨n, hn⟩
      exact (not_lt_of_ge hp) (hn ▸ (hq n).2.1)
    simp only [b, dif_neg hnot]
  have assigned (n : S) : b (q n) = q n - (n : ℕ) % (q n) := by
    have h : ∃ j : S, q j = q n := ⟨n, rfl⟩
    have he : Classical.choose h = n := q.injective (Classical.choose_spec h)
    simp only [b, dif_pos h, he]
  have allPrime : ∀ p ∈ x.primesLE ∪ V, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact Nat.prime_of_mem_primesLE h
    · exact (hV p h).1
  have prodBound : (∏ p ∈ x.primesLE ∪ V, p) ≤ primorial x * (x^2)^S.card := by
    rw [Finset.prod_union hdisj, ← primorial_eq_prod_primesLE, ← hcard, ← Finset.prod_const]
    exact Nat.mul_le_mul_left _ (Finset.prod_le_prod (fun _ _ ↦ Nat.zero_le _) fun p hp ↦ (hV p hp).2.2)
  obtain ⟨A, hA, hbound, hres⟩ := agr_crt_interval (x.primesLE ∪ V) b (x^2) allPrime
  refine ⟨A, hA, hbound.trans (Nat.add_le_add_left prodBound _), ?_, ?_⟩
  · intro p hp pp
    have hmem : p ∈ x.primesLE ∪ V := Finset.mem_union_left _ (Nat.mem_primesLE.mpr ⟨hp, pp⟩)
    simpa only [small p hp] using hres p hmem
  · intro n hn hprime
    let j : S := ⟨n, hn⟩
    let p := q j
    have pV : p ∈ V := Finset.mem_map_of_mem q (Finset.mem_univ j)
    have cong : A ≡ b p [MOD p] := hres p (Finset.mem_union_right _ pV)
    rw [show b p = p - n % p from assigned j] at cong
    have shift := cong.add (Nat.mod_modEq n p).symm
    rw [Nat.sub_add_cancel (Nat.mod_lt n (hq j).1.pos).le] at shift
    have hd : p ∣ A+n := Nat.modEq_zero_iff_dvd.mp (shift.trans Nat.modulus_modEq_zero)
    have eq : p = A+n := (Nat.prime_dvd_prime_iff_eq (hq j).1 hprime).mp hd
    have hp : p ≤ x^2 := (hq j).2.2
    omega

#print axioms agr_crt_interval
#print axioms agr_crt

end FiveSeedForest
