import Hebe41Mod

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 2000

variable {n s j p q F : ℕ} {S : Finset ℕ}

noncomputable def hbeFactors (n : ℕ) (S : Finset ℕ) (F : ℕ) : Finset ℕ :=
  (crdOutside n S).filter (fun q => q ∣ F)

theorem hbe_pos (n : ℕ) (S : Finset ℕ) (F : ℕ) :
    0 < ∏ p ∈ hbeFactors n S F, p :=
  prod_pos fun _ h => (Nat.prime_of_mem_primeFactors (mem_sdiff.mp (mem_filter.mp h).1).1).pos

/-- A shift factor with dyadic valuation one needs only one copy of
every outside prime, provided no repeated label occurs twice. -/
theorem hbe_factors (D : Data n S) (pm : p ∈ crdOutside n S)
    (dv : F ∣ crdPower n p + 1) (res : F%4 = 2)
    (square : ∀ q ∈ S, ¬q^2 ∣ F) :
    F ∣ 2 * ∏ q ∈ hbeFactors n S F, q := by
  have nz : F ≠ 0 := by omega
  have hit : F ∣ 2*n := by
    rw [←prod_eq_two_mul D.perfect]
    apply dv.trans
    rw [crdPower, Nat.add_comm]
    exact dvd_prod_of_mem (fun r => 1+r^n.factorization r) (mem_sdiff.mp pm).1
  have pos := Nat.mul_pos Nat.zero_lt_two (hbe_pos n S F)
  apply (Nat.factorization_le_iff_dvd nz pos.ne').mp
  intro q
  by_cases pr : q.Prime
  · by_cases qd : q ∣ F
    · have once : F.factorization q ≤ 1 := by
        by_contra! two
        have sq : q^2 ∣ F := (pr.pow_dvd_iff_le_factorization nz).mpr two
        by_cases eq : q = 2
        · subst q
          exact (by omega : ¬4 ∣ F) sq
        have co := (Nat.coprime_two_right.mpr (pr.odd_of_ne_two eq)).pow_left 2
        have qm := (D.repeated q).mpr ⟨pr, eq, co.dvd_of_dvd_mul_left (sq.trans hit)⟩
        exact square q qm sq
      apply once.trans
      apply pr.factorization_pos_of_dvd pos.ne'
      by_cases eq : q = 2
      · rw [eq]
        exact dvd_mul_right _ _
      have qm : q ∈ hbeFactors n S F :=
        mem_filter.mpr ⟨ctn_force D pr eq pm (qd.trans dv), qd⟩
      exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun r => r) qm) _
    rw [Nat.factorization_eq_zero_of_not_dvd qd]
    exact Nat.zero_le _
  rw [Nat.factorization_eq_zero_of_not_prime _ pr]
  exact Nat.zero_le _

theorem hbe_avoid (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 41) (sm : s ∈ S) (qm : q ∈ S) :
    ¬q ∣ crdPower n s + 1 := by
  refine crs_avoid D ?_ qm
  have low : 8 ≤ hbeMin s := by unfold hbeMin; split <;> decide
  exact (pow_dvd_pow 2 low).trans (hbe_lower D large shape sm)

theorem hbe_large (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 41) (sm : s ∈ S) (lo : hbeMin s ≤ j)
    (dv : s^(2^j)+1 ∣ crdPower n s+1)
    (qm : q ∈ hbeFactors n S (s^(2^j)+1)) : q ∈ eucBig n S 20 := by
  obtain ⟨qo, qd⟩ := mem_filter.mp qm
  have out : q ∉ S := fun h => hbe_avoid D large shape sm h (qd.trans dv)
  obtain ⟨eq, pr, res⟩ := crl_plain D qo out
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨qo, out⟩, ?_⟩
  by_contra! small
  rcases hbe_hit (shape ▸ sm) lo pr res qd small with rfl|rfl|rfl
  · exact cne_avoid D qo (v := 5) (by decide) (by decide) (by rw [eq]; decide)
  · exact cne_avoid D qo (v := 4337) (by decide) (by decide) (by rw [eq]; decide)
  exact euc_used D large qo (r := 13) (by decide) (by decide) (by norm_num : Nat.Prime 7)
    (by decide) (by decide) (by decide) (by rw [eq]; decide)

theorem hbe_size (sm : s ∈ crlLabels 41) (lo : hbeMin s ≤ j) : 11^512 ≤ s^(2^j) := by
  have low : 11 ≤ s := by
    simp only [crlLabels, mem_insert, mem_singleton] at sm
    omega
  have base : 9 ≤ hbeMin s := by unfold hbeMin; split <;> decide
  exact (Nat.pow_le_pow_left low 512).trans (Nat.pow_le_pow_right (by omega)
    (Nat.pow_le_pow_right Nat.zero_lt_two (base.trans lo)))

/-- A pure shift has a large ordinary factor. If no second factor is
available then the shift equals twice the first factor. -/
theorem hbe_root (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 41) (sm : s ∈ S) (lo : hbeMin s ≤ j) (hi : j < 89)
    (dv : s^(2^j)+1 ∣ crdPower n s+1) :
    ∃ q ∈ eucBig n S 20, q ∣ crdPower n s+1 ∧
      (s^(2^j)+1 = 2*q ∨ ∃ r ∈ eucBig n S 20, r ≠ q ∧ r ∣ crdPower n s+1) := by
  let F := s^(2^j)+1
  let L := hbeFactors n S F
  have rem := (hbe_shift (shape ▸ sm) lo hi).1
  have res : F%4 = 2 := by unfold F; omega
  have miss (p : ℕ) (pm : p ∈ S) (hit : p^2 ∣ F) :=
    hbe_avoid D large shape sm pm (((dvd_pow_self p (by decide : 2 ≠ 0)).trans hit).trans dv)
  have div : F ∣ 2 * ∏ p ∈ L, p := hbe_factors D (crd_cover D sm) dv res miss
  have ne : L.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, prod_empty, mul_one] at div
    have up := Nat.le_of_dvd Nat.zero_lt_two div
    have lower := (by decide : 2 ≤ 11^512).trans (hbe_size (shape ▸ sm) lo)
    exact (Nat.not_succ_le_self _) (up.trans lower)
  obtain ⟨q, qm⟩ := ne
  have hit : q ∣ F := (mem_filter.mp qm).2
  refine ⟨q, hbe_large D large shape sm lo dv qm, hit.trans dv, ?_⟩
  by_cases second : ∃ r ∈ L, r ≠ q
  · obtain ⟨r, rm, diff⟩ := second
    exact Or.inr ⟨r, hbe_large D large shape sm lo dv rm, diff, (mem_filter.mp rm).2.trans dv⟩
  have only : L = {q} := by
    ext r
    rw [mem_singleton]
    exact ⟨fun h => Classical.byContradiction fun d => second ⟨r,h,d⟩, fun e => e.symm ▸ qm⟩
  rw [only, prod_singleton] at div
  have qo := (mem_filter.mp qm).1
  have pr := Nat.prime_of_mem_primeFactors (mem_sdiff.mp qo).1
  have two : q ≠ 2 := fun e => (mem_sdiff.mp qo).2 (mem_insert.mpr (Or.inl e))
  have co := Nat.coprime_two_left.mpr (pr.odd_of_ne_two two)
  exact Or.inl (Nat.dvd_antisymm div (co.mul_dvd_of_dvd_of_dvd (by omega) hit))

#print axioms hbe_pos
#print axioms hbe_factors
#print axioms hbe_avoid
#print axioms hbe_large
#print axioms hbe_size
#print axioms hbe_root

end FiveSeedForest
