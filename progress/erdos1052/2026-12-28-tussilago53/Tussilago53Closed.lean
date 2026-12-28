import Tulipa53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n F G q r t u : ℕ} {S : Finset ℕ}

/-- A divisor of the binary seed free of 3 generates only anchor vertices. -/
theorem tus_inside (D : Data n S) (div : F ∣ 2^padicValNat 2 n+1) (no : ¬3 ∣ F) :
    forest (ordinary n S) F ⊆ anchorForest n S := by
  intro q qm
  refine mem_erase.mpr ⟨fun eq => arn_no_three D no (eq ▸ qm), ?_⟩
  unfold sourceForest
  rw [canopy_seed]
  exact arn_mono _ div qm

/-- A parent in the full anchor forest of a vertex in the smaller
forest already belongs to the smaller forest. -/
theorem tus_parent (D : Data n S) (div : F ∣ 2^padicValNat 2 n+1)
    (no : ¬3 ∣ F) (rm : r ∈ anchorForest n S) (qm : q ∈ forest (ordinary n S) F)
    (dv : q ∣ r+1) : r ∈ forest (ordinary n S) F := by
  have C := chr_anchor n S
  have ro := mem_of_mem_erase (C.1 rm)
  have qo := (mem_filter.mp qm).1
  rcases seed_or_parent qm with root | ⟨p, pm, child⟩
  · exact (tul_root D (tus_inside D div no qm) (root.trans div) r rm dv).elim
  have same : r = p := by
    by_contra ne
    obtain ⟨mf, q2, qs⟩ := mem_filter.mp qo
    exact separated D (mem_filter.mp ro).1 (mem_filter.mp child.1).1 ne
      (Nat.prime_of_mem_primeFactors mf) q2 qs
      (arn_shifted_dvd D ro dv) (arn_shifted_dvd D child.1 child.2.2)
  exact same.symm ▸ pm

/-- Both sides are closed under ordinary children. No explicit
factorization of the complementary binary seed is needed. -/
theorem tus_closed (D : Data n S) (div : F ∣ 2^padicValNat 2 n+1) (no : ¬3 ∣ F) :
    let W := forest (ordinary n S) F
    W ⊆ anchorForest n S ∧ chrClosed n S W ∧ chrClosed n S (anchorForest n S \ W) := by
  intro W
  have C := chr_anchor n S
  have sub := tus_inside D div no
  refine ⟨sub, ⟨sub.trans C.1, ?_⟩, ⟨sdiff_subset.trans C.1, ?_⟩⟩
  · intro r rm q qm dv
    have qo := mem_of_mem_erase qm
    obtain ⟨ro, x, xm, xd, path⟩ := mem_filter.mp rm
    exact mem_filter.mpr ⟨qo, x, xm, xd, path.tail ⟨ro, qo, dv⟩⟩
  intro r rm q qm dv
  obtain ⟨inside, out⟩ := mem_sdiff.mp rm
  exact mem_sdiff.mpr ⟨C.2 r inside q qm dv, fun hit => out (tus_parent D div no inside hit dv)⟩

theorem tus_disjoint (D : Data n S)
    (first : F ∣ 2^padicValNat 2 n+1) (second : G ∣ 2^padicValNat 2 n+1)
    (cop : F.Coprime G) :
    Disjoint (forest (ordinary n S) F) (forest (ordinary n S) G) :=
  arn_disjoint D (seed_shiftProduct_dvd D (cop.mul_dvd_of_dvd_of_dvd first second)
    (filter_subset _ _)) cop

/-- A common prime factor of the two restricted seeds would give
two different orders for the same element. -/
theorem tus_prime_disjoint (D : Data n S) (tp : t.Prime) (up : u.Prime)
    (td : t ∣ padicValNat 2 n) (ud : u ∣ padicValNat 2 n) (ne : t ≠ u) :
    Disjoint (arnForest n S t) (arnForest n S u) := by
  have start := arn_start D
  have a := arn_restrict start td
  have b := arn_restrict start ud
  have left := (arn_factor a.odd).trans (aty_lift start.odd td)
  have right := (arn_factor b.odd).trans (aty_lift start.odd ud)
  apply tus_disjoint D left right
  by_contra bad
  obtain ⟨p, pr, pt, pu⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have x := (aph_factor D a.base tp a.odd (arn_identity a.odd) pr pt).2.1
  have y := (aph_factor D b.base up b.odd (arn_identity b.odd) pr pu).2.1
  exact ne (x.symm.trans y)

#print axioms tus_inside
#print axioms tus_parent
#print axioms tus_closed
#print axioms tus_disjoint
#print axioms tus_prime_disjoint

end FiveSeedForest
