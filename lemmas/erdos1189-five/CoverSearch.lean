import CoverEnumeration
import Mathlib.Data.List.Sublists

namespace Erdos1189.Enumeration

/-- The next uncovered integer must lie in one remaining residue class, fixing its residue. -/
def possible : ℕ → List ℕ → List ℕ → Bool
  | _, _, [] => true
  | 0, _, _ :: _ => false
  | n+1, ms, z :: zs =>
    ms.any fun m => possible n (ms.erase m) (zs.filter fun x => x%m != z%m)

private theorem possible_of_covers (fuel : ℕ) (ms U : List ℕ) (a : ℕ → ℤ)
    (len : ms.length ≤ fuel)
    (h : ∀ z ∈ U, ∃ m ∈ ms, (z:ℤ) ≡ a m [ZMOD (m:ℤ)]) :
    possible fuel ms U = true := by
  induction fuel generalizing ms U with
  | zero =>
    cases U with
    | nil => rfl
    | cons z zs =>
      obtain ⟨m,hm,_⟩ := h z (by simp)
      have : ms = [] := List.length_eq_zero_iff.mp (by omega)
      simp [this] at hm
  | succ n ih =>
    cases U with
    | nil => rfl
    | cons z zs =>
      obtain ⟨m,hm,hz⟩ := h z (by simp)
      simp only [possible, List.any_eq_true]
      refine ⟨m,hm,ih _ _ ?_ ?_⟩
      · rw [List.length_erase_of_mem hm]
        omega
      · intro x hx
        obtain ⟨hx,hn⟩ := List.mem_filter.mp hx
        obtain ⟨d,hd,hxd⟩ := h x (by simp [hx])
        refine ⟨d,?_,hxd⟩
        have ne : d ≠ m := by
          rintro rfl
          have eq := Int.natCast_modEq_iff.mp (hxd.trans hz.symm)
          simp [Nat.ModEq] at eq
          simp [eq] at hn
        exact (List.mem_erase_of_ne ne).mpr hd

/-- Anchor the first modulus at residue zero, by translating the entire covering system. -/
def candidate (w : ℕ) : List ℕ → Bool
  | [] => false
  | m :: ms => possible ms.length ms ((List.range w).filter fun z => z%m != 0)

theorem candidate_of_covering (w : ℕ) (M : Finset ℕ) (hM : IsCoveringSet M) (L : List ℕ)
    (mem : ∀ m, m ∈ L ↔ m ∈ M) : candidate w L = true := by
  obtain ⟨_,a,h⟩ := hM
  cases L with
  | nil =>
    obtain ⟨d,hd,_⟩ := h 0
    simpa using (mem d).mpr hd
  | cons m ms =>
    apply possible_of_covers _ _ _ (fun d => a d - a m) le_rfl
    intro z hz
    obtain ⟨_,hn⟩ := List.mem_filter.mp hz
    obtain ⟨d,hd,cong⟩ := h (z + a m)
    have cong' : (z:ℤ) ≡ a d - a m [ZMOD (d:ℤ)] := by
      simpa using cong.sub_right (a m)
    refine ⟨d,?_,cong'⟩
    rcases List.mem_cons.mp ((mem d).mpr hd) with eq | hd'
    · subst d
      simp only [sub_self] at cong'
      have eq := (Int.natCast_modEq_iff (a := z) (b := 0) (n := m)).mp cong'
      simp [Nat.ModEq] at eq
      simp [eq] at hn
    · exact hd'

/-- A search among ordered lists of distinct moduli between 2 and B. -/
def candidates (B k w : ℕ) : List (List ℕ) :=
  ((List.range' 2 (B-1)).sublistsLen k).filter (candidate w)

theorem mem_candidates {B k : ℕ} (w : ℕ) {M : Finset ℕ} (irr : IsIrreducibleCoveringSet M)
    (size : M.card = k) (bound : ∀ m ∈ M, m ≤ B) :
    ∃ L ∈ candidates B k w, L.toFinset = M := by
  let base := List.range' 2 (B-1)
  let L := base.filter (fun m => decide (m ∈ M))
  have mem (m : ℕ) : m ∈ L ↔ m ∈ M := by
    simp only [L,base,List.mem_filter,List.mem_range'_1,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨⟨irr.1.1 m h, by have := bound m h; have := irr.1.1 m h; omega⟩,h⟩⟩
  have eq : L.toFinset = M := by ext m; simpa using mem m
  have ndb : base.Nodup := List.nodup_range'
  have nd : L.Nodup := ndb.filter _
  refine ⟨L,List.mem_filter.mpr ⟨List.mem_sublistsLen.mpr ⟨List.filter_sublist,?_⟩,
    candidate_of_covering w M irr.1 L mem⟩,eq⟩
  rw [← size,← eq,List.toFinset_card_of_nodup nd]

end Erdos1189.Enumeration
