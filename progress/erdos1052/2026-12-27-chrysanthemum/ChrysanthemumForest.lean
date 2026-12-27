import ChrysanthemumTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n p q r k : ℕ} {S W : Finset ℕ}

/-- A set of ordinary vertices away from 3 containing all their ordinary children. -/
def chrClosed (n : ℕ) (S W : Finset ℕ) : Prop :=
  W ⊆ (ordinary n S).erase 3 ∧
    ∀ r ∈ W, ∀ p ∈ (ordinary n S).erase 3, p ∣ r+1 → p ∈ W

theorem chr_anchor (n : ℕ) (S : Finset ℕ) : chrClosed n S (anchorForest n S) := by
  refine ⟨ced_anchor n S, ?_⟩
  intro r rm p pm dv
  obtain ⟨ne, po⟩ := mem_erase.mp pm
  obtain ⟨ro, x, xm, xd, path⟩ := mem_filter.mp (mem_of_mem_erase rm)
  exact mem_erase.mpr ⟨ne, mem_filter.mpr ⟨po, x, xm, xd, path.tail ⟨ro, po, dv⟩⟩⟩

theorem chr_child (D : Data n S) (C : chrClosed n S W) (rm : r ∈ W)
    (pr : p.Prime) (ne : p ≠ 2) (out : p ∉ S) (dv : p ∣ r+1) : p ∈ W := by
  obtain ⟨r3, ro⟩ := mem_erase.mp (C.1 rm)
  have mod := ordinary_mod_three D ro r3
  have p3 : p ≠ 3 := by rintro rfl; omega
  obtain ⟨pm, r2, rs⟩ := mem_filter.mp ro
  have pn := ordinary_successor D (Nat.prime_of_mem_primeFactors pm) r2 rs
    (Nat.dvd_of_mem_primeFactors pm) pr ne dv
  exact C.2 r rm p (mem_erase.mpr ⟨p3, mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨pr, pn, D.perfect.2.ne'⟩, ne, out⟩⟩) dv

theorem chr_support (D : Data n S) (C : chrClosed n S W) (leaf : r ∈ arn_terminals W) :
    (r+1).primeFactors ⊆ insert 2 S := by
  obtain ⟨rm, no⟩ := mem_filter.mp leaf
  intro p pm
  obtain ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp pm
  by_contra miss
  obtain ⟨ne, out⟩ := not_or.mp (fun h => miss (mem_insert.mpr h))
  exact no p (chr_child D C rm pr ne out dv) dv

/-- Choose the least available ordinary child, simultaneously for all nonterminals. -/
theorem chr_injection (D : Data n S) (sub : W ⊆ (ordinary n S).erase 3) :
    ∃ f : ℕ → ℕ, Set.InjOn f ↑(W \ arn_terminals W) ∧
      ∀ r ∈ W \ arn_terminals W, f r ∈ W ∧ f r ∣ r+1 ∧
        ∀ p ∈ W, p ∣ r+1 → f r ≤ p := by
  let U := W \ arn_terminals W
  have existsChild (r : ℕ) (rm : r ∈ U) : (ordinaryChildren W r).Nonempty := by
    obtain ⟨rt, abs⟩ := mem_sdiff.mp rm
    by_contra no
    exact abs (mem_filter.mpr ⟨rt, fun p pm dv => no ⟨p, mem_filter.mpr ⟨pm, dv⟩⟩⟩)
  let f (r : ℕ) := if h : r ∈ U then (ordinaryChildren W r).min' (existsChild r h) else 0
  have spec (r : ℕ) (rm : r ∈ U) : f r ∈ W ∧ f r ∣ r+1 ∧
      ∀ p ∈ W, p ∣ r+1 → f r ≤ p := by
    simp only [f, dif_pos rm]
    have m := mem_filter.mp ((ordinaryChildren W r).min'_mem (existsChild r rm))
    exact ⟨m.1, m.2, fun p pm dv => min'_le (ordinaryChildren W r) p (mem_filter.mpr ⟨pm, dv⟩)⟩
  refine ⟨f, ?_, spec⟩
  intro r rm s sm eq
  have a := spec r rm
  have b := spec s sm
  rw [←eq] at b
  by_contra ne
  obtain ⟨qm, q2, qs⟩ := mem_filter.mp (mem_of_mem_erase (sub a.1))
  have rr := mem_of_mem_erase (sub (mem_sdiff.mp rm).1)
  have ss := mem_of_mem_erase (sub (mem_sdiff.mp sm).1)
  exact separated D (mem_filter.mp rr).1 (mem_filter.mp ss).1 ne
    (Nat.prime_of_mem_primeFactors qm) q2 qs
    (arn_shifted_dvd D rr a.2.1) (arn_shifted_dvd D ss b.2.1)

theorem chr_multiplier (D : Data n S) (C : chrClosed n S W)
    (rm : r ∈ W) (qm : q ∈ W) (eq : r+1 = q*k)
    (least : ∀ p ∈ W, p ∣ r+1 → q ≤ p) :
    k%6 = 2 ∧ ¬5 ∣ k ∧ (k = 14 → q ≤ 7) ∧ (k = 26 → q ≤ 13) ∧
      padicValNat 2 (r+1) = padicValNat 2 k := by
  obtain ⟨rp, res⟩ := ced_spec D (C.1 rm)
  obtain ⟨qp, mod⟩ := ced_spec D (C.1 qm)
  have rem : k%6 = 2 := by
    have h := congrArg (fun z : ℕ => z%6) eq
    rw [Nat.add_mod, res, Nat.mul_mod, mod, one_mul, Nat.mod_mod] at h
    exact h.symm
  refine ⟨rem, ?_, ?_, ?_, ?_⟩
  · intro hit
    obtain ⟨pm, r2, out⟩ := mem_filter.mp (mem_of_mem_erase (C.1 rm))
    exact D.noFive (ordinary_successor D rp r2 out (Nat.dvd_of_mem_primeFactors pm)
      Nat.prime_five (by decide) (by rw [eq]; exact dvd_mul_of_dvd_right hit q))
  · intro h
    have out : 7 ∉ S := by rcases D.shape with e|e <;> rw [e] <;> decide
    have dv : 7 ∣ r+1 := by
      rw [eq, h]
      exact dvd_mul_of_dvd_right (by decide : 7 ∣ 14) _
    exact least _ (chr_child D C rm (by norm_num) (by decide) out dv) dv
  · intro h
    have out : 13 ∉ S := by rcases D.shape with e|e <;> rw [e] <;> decide
    have dv : 13 ∣ r+1 := by
      rw [eq, h]
      exact dvd_mul_of_dvd_right (by decide : 13 ∣ 26) _
    exact least _ (chr_child D C rm (by norm_num) (by decide) out dv) dv
  have odd : ¬2 ∣ q := by omega
  rw [eq, padicValNat.mul qp.ne_zero (show k ≠ 0 by omega),
    padicValNat.eq_zero_of_not_dvd odd, zero_add]

#print axioms chr_anchor
#print axioms chr_child
#print axioms chr_support
#print axioms chr_injection
#print axioms chr_multiplier

end FiveSeedForest
