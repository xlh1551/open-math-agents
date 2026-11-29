import Ternary764Forks
open Finset
namespace Ternary764.Forest

def exceptions (S : Finset ℕ) := S ∩ ((high S ∪ supplier S) ∪ fork S ∪
    (supplier S).image (fun r => 4*r-1))

theorem leaf_subset {B k : ℕ} {S : Finset ℕ} (H : Completion B k S) :
    leaf S ⊆ high S ∪ supplier S := by
  intro q qm
  obtain ⟨qs,degree⟩ := Finset.mem_filter.mp qm
  by_contra no
  have e : ¬8∣q+1 := fun h => no (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨qs,h⟩))
  have t : ¬3∣q+1 := fun h => no (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨qs,h⟩))
  obtain ⟨r,rm,eq⟩ := unary H qs t e (by omega)
  have d : r∣q+1 := by
    rcases eq with eq|⟨eq,_⟩ <;> rw [eq] <;> exact dvd_mul_left .. 
  have rmem : r∈kids S q := Finset.mem_filter.mpr ⟨rm,d⟩
  have pos := Finset.card_pos.mpr ⟨r,rmem⟩
  omega

theorem regular {B k : ℕ} {S : Finset ℕ} (H : Completion B k S) :
    ∀ q∈S, q∉exceptions S → ∃ r∈S, q+1=2*r := by
  intro q qs ne
  have outside : q∉(high S ∪ supplier S) ∪ fork S ∪ (supplier S).image (fun r => 4*r-1) :=
    fun h => ne (Finset.mem_inter.mpr ⟨qs,h⟩)
  simp only [Finset.mem_union,not_or] at outside
  have e : ¬8∣q+1 := fun h => outside.1.1.1 (Finset.mem_filter.mpr ⟨qs,h⟩)
  have t : ¬3∣q+1 := fun h => outside.1.1.2 (Finset.mem_filter.mpr ⟨qs,h⟩)
  have f : ¬2≤(kids S q).card := fun h => outside.1.2 (Finset.mem_filter.mpr ⟨qs,h⟩)
  obtain ⟨r,rm,eq|⟨eq,three⟩⟩ := unary H qs t e (by omega)
  · exact ⟨r,rm,eq⟩
  · exact False.elim (outside.2 (Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨rm,three⟩,by omega⟩))

theorem exception_count_of_card {B k N : ℕ} {S : Finset ℕ} (H : Completion B k S)
    (hN : (high S).card ≤ N) : (exceptions S).card ≤ 2*N + 3*764 := by
  have sN := supplier_count H
  have uN := Finset.card_union_le (high S) (supplier S)
  have fN := (fork_count H).trans (Finset.card_le_card (leaf_subset H))
  let E := (high S ∪ supplier S) ∪ fork S
  let U := (supplier S).image (fun r => 4*r-1)
  have pN : U.card≤(supplier S).card := Finset.card_image_le
  have eN : E.card ≤ (high S ∪ supplier S).card+(fork S).card := Finset.card_union_le .. 
  have aN : (exceptions S).card ≤ (E∪U).card := Finset.card_le_card Finset.inter_subset_right
  have eu := Finset.card_union_le E U
  omega

theorem exception_count {B k L : ℕ} {S : Finset ℕ} (H : Completion B k S)
    (cap : ∀ q∈S, 8∣q+1 → q≤L) :
    (exceptions S).card ≤ 2*(L+1)+3*764 := by
  have hi : high S ⊆ Finset.range (L+1) := by
    intro q qm
    obtain ⟨qs,e⟩ := Finset.mem_filter.mp qm
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (cap q qs e))
  have hN : (high S).card ≤ L+1 := by simpa using Finset.card_le_card hi
  exact exception_count_of_card H hN

end Ternary764.Forest
