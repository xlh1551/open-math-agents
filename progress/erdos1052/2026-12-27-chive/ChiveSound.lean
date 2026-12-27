import ChivePrefix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

variable {t r v w : ℕ} {xs : List ℕ}

theorem chi_sound (D : Data n S) (cost : oddCost S (sourceForest n S 2) = 4)
    (shape : S = crlLabels t) (ht : t = 41 ∨ t = 53) (fuel : ℕ)
    (off : w ≤ 4)
    (many : 10-w ≤ ((crdOutside n S \ xs.toFinset).filter fun p => 2^50 ≤ crdPower n p).card)
    (plain : ∀ p ∈ crdOutside n S \ xs.toFinset, crdPower n p < 2^50 → p ∉ S)
    (sub : xs.toFinset ⊆ crdOutside n S)
    (pay : 2^v ∣ ∏ p ∈ xs.toFinset, (crdPower n p+1))
    (last : ∀ p ∈ crdOutside n S \ xs.toFinset, r < crdPower n p) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    let A := aubOdd S T * ∏ p ∈ xs.toFinset, (crdPower n p+1)
    let B := 2^m * ∏ p ∈ xs.toFinset, crdPower n p
    chiTree t fuel xs r A B (m-v+w) ≠ true := by
  induction fuel generalizing xs r v with
  | zero => simp [chiTree]
  | succ f ih =>
    intro T m A B ok
    rw [chiTree] at ok
    obtain ⟨slots, ab, branch⟩ := chi_prefix D cost off many plain sub pay
    change v+10 ≤ m+w at slots
    change A < B at ab
    have room : 10 ≤ m-v+w := by omega
    have gap := chi_gap ab room ok
    obtain ⟨q, mem, low, below, left, right, div, out, eq, qp, res⟩ :=
      branch.resolve_left (Nat.sub_pos_iff_lt.mp gap).not_ge
    obtain ⟨qo, fresh⟩ := mem_sdiff.mp mem
    have prev := last q mem
    have spec : ∀ p ∈ xs.toFinset, p.Prime ∧ p ≠ 2 := by
      intro p h
      obtain ⟨pn, avoid⟩ := mem_sdiff.mp (sub h)
      exact ⟨Nat.prime_of_mem_primeFactors pn, fun e => avoid (mem_insert.mpr (Or.inl e))⟩
    have many' : 10-w ≤
        ((crdOutside n S \ (q::xs).toFinset).filter fun p => 2^50 ≤ crdPower n p).card := by
      rw [List.toFinset_cons]
      apply many.trans
      apply card_le_card
      intro p h
      obtain ⟨pm, tall⟩ := mem_filter.mp h
      obtain ⟨po, miss⟩ := mem_sdiff.mp pm
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨po, ?_⟩, tall⟩
      intro bad
      rcases mem_insert.mp bad with rfl|old
      · exact below.not_ge tall
      exact miss old
    have plain' : ∀ p ∈ crdOutside n S \ (q::xs).toFinset, crdPower n p < 2^50 → p ∉ S := by
      rw [List.toFinset_cons]
      intro p h
      obtain ⟨po, miss⟩ := mem_sdiff.mp h
      exact plain p (mem_sdiff.mpr ⟨po, fun a => miss (mem_insert_of_mem a)⟩)
    have sub' : (q::xs).toFinset ⊆ crdOutside n S := by
      rw [List.toFinset_cons]
      exact insert_subset qo sub
    have last' : ∀ p ∈ crdOutside n S \ (q::xs).toFinset, q < crdPower n p := by
      rw [List.toFinset_cons]
      intro p h
      obtain ⟨po, miss⟩ := mem_sdiff.mp h
      have old : p ∈ crdOutside n S \ xs.toFinset :=
        mem_sdiff.mpr ⟨po, fun a => miss (mem_insert_of_mem a)⟩
      have prev' := low p old
      rw [eq] at prev'
      by_contra! le
      have peq := (crl_plain D po (plain p old (le.trans_lt (eq ▸ below)))).1
      exact miss (mem_insert.mpr (Or.inl (peq.symm.trans (le.antisymm prev'))))
    have pay' (i : ℕ) (hit : 2^i ∣ q+1) :
        2^(v+i) ∣ ∏ p ∈ (q::xs).toFinset, (crdPower n p+1) := by
      rw [List.toFinset_cons, prod_insert fresh, eq, add_comm v i, pow_add]
      exact mul_dvd_mul hit pay
    have budget (i : ℕ) (hit : 2^i ∣ q+1) : i+10 ≤ m-v+w := by
      have h : v+i+10 ≤ m+w := (chi_prefix D cost off many' plain' sub' (pay' i hit)).1
      omega
    rw [eq] at below prev left right div
    obtain ⟨i, hit, checked⟩ :=
      chi_step ht shape spec qp out res below prev ab room left right div budget ok
    have child := ih many' plain' sub' (pay' i hit) last'
    dsimp only at child
    rw [List.toFinset_cons, prod_insert fresh, prod_insert fresh, eq,
      mul_comm (q+1), mul_comm q, ←mul_assoc, ←mul_assoc] at child
    have bd := budget i hit
    rw [show m-v+w-i = m-(v+i)+w by omega] at checked
    exact child checked

#print axioms chi_sound

end FiveSeedForest
