import DigitalisWeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n m v X Y : ℕ} {S V U : Finset ℕ} {b : Bool}

theorem dgt_limit (cap : m ≤ 62) (le : v ≤ 49) (mv : v ≤ m)
    (low : X ≤ 121) (weight : Y * 2^(if b then 32 else 0) ≤ 256^v*2^30) :
    2^(m-v) * (X * Y) ≤ 2^(if b then 410 else 442) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (if b then 32 else 0))
  calc
    _ = 2^(m-v) * (X * (Y * 2^(if b then 32 else 0))) := by rw [mul_assoc, mul_assoc X]
    _ ≤ 2^(m-v) * (2^7 * (256^v*2^30)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (low.trans (by decide)) weight)
    _ = 2^(m-v+(7+(8*v+30))) := by
      rw [show (256:ℕ) = 2^8 by decide, ←pow_mul, ←pow_add, ←pow_add, ←pow_add]
    _ ≤ 2^442 := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    _ = _ := by rw [←pow_add]; split <;> rfl

theorem dgt_spend (D : Data n S)
    (mem : ∀ q, q ∈ V ↔ q ∈ crdOutside n S ∧ q ∉ S ∧ q < 58000)
    (many : 8 ≤ (deuBig n S).card) :
    let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
    let v := ∑ q ∈ V, branchCost q
    v+13 ≤ m ∧ 2^v ∣ ∏ q ∈ V, (crdPower n q+1) := by
  intro m v
  have dis : Disjoint S (deuBig n S) := disjoint_left.mpr fun _ sm h =>
    (mem_sdiff.mp (mem_filter.mp h).1).2 sm
  have sub : S ∪ deuBig n S ⊆ crdOutside n S \ V := by
    intro p pm
    rcases mem_union.mp pm with sm|h
    · exact mem_sdiff.mpr ⟨crd_cover D sm, fun h => ((mem p).mp h).2.1 sm⟩
    obtain ⟨po, big⟩ := mem_filter.mp h
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp po).1, fun h => big.not_gt ((mem p).mp h).2.2⟩
  have count := card_le_card sub
  have five : S.card = 5 := by rcases D.shape with e|e <;> rw [e] <;> decide
  rw [card_union_of_disjoint dis, five] at count
  have pay : 2^v ∣ ∏ q ∈ V, (crdPower n q+1) := by
    unfold v
    rw [←prod_pow_eq_pow_sum]
    apply prod_dvd_prod_of_dvd
    intro q qm
    obtain ⟨po, out, _⟩ := (mem q).mp qm
    rw [(crl_plain D po out).1]
    exact (padicValNat_dvd_iff_le (Nat.succ_ne_zero q)).mpr le_rfl
  have bound : v+(crdOutside n S \ V).card ≤ m :=
    crl_budget D (fun q h => ((mem q).mp h).1) pay
  exact ⟨by omega, pay⟩

/-- All the binary places in V and the powers of the selected children
divide its shifted product together. The latter are odd. -/
theorem dgt_children (D : Data n S)
    (mem : ∀ q, q ∈ V ↔ q ∈ crdOutside n S ∧ q ∉ S ∧ q < 58000)
    (pay : 2^v ∣ ∏ q ∈ V, (crdPower n q+1)) :
    ∃ Z ⊆ V, Z.card = (V \ arn_terminals V).card ∧
      2^v * (∏ p ∈ Z, crdPower n p) ∣ ∏ p ∈ V, (crdPower n p+1) := by
  let I := V \ arn_terminals V
  have below : I ⊆ V := sdiff_subset
  have plain (q : ℕ) (qm : q ∈ V) : crdPower n q = q :=
    (crl_plain D ((mem q).mp qm).1 ((mem q).mp qm).2.1).1
  obtain ⟨f, inj, spec⟩ := chr_injection D (deu_closed D mem).1
  have inc : I.image f ⊆ V := by
    intro p pm
    obtain ⟨q, qm, rfl⟩ := mem_image.mp pm
    exact (spec q qm).1
  have cop : Nat.Coprime 2 (∏ p ∈ I.image f, crdPower n p) :=
    Nat.coprime_prod_right_iff.mpr fun p h =>
      Nat.coprime_two_left.mpr (crd_odd ((mem p).mp (inc h)).1)
  refine ⟨I.image f, inc, card_image_of_injOn inj,
    (cop.pow_left v).mul_dvd_of_dvd_of_dvd pay ?_⟩
  apply dvd_trans _ (prod_dvd_prod_of_subset _ _ (fun q => crdPower n q+1) below)
  rw [prod_image inj]
  apply prod_dvd_prod_of_dvd
  intro q qm
  rw [plain _ (spec q qm).1, plain _ (below qm)]
  exact (spec q qm).2.1

theorem dgt_reduce {Z : Finset ℕ} (D : Data n S) (sub : U ⊆ crdOutside n S)
    (small : V ⊆ crdOutside n S \ U) (inside : Z ⊆ V)
    (mv : v ≤ padicValNat 2 n+1-charge (sourceForest n S 2) 2)
    (div : 2^v * (∏ p ∈ Z, crdPower n p) ∣ ∏ p ∈ V, (crdPower n p+1)) :
    let J := crdOutside n S \ U
    let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
    let B := 2^(m-v) * ((∏ p ∈ J \ V, crdPower n p) * ∏ p ∈ V \ Z, crdPower n p)
    0 < B ∧ ∃ A : ℕ, A * (∏ p ∈ U, (crdPower n p+1)) = B * ∏ p ∈ U, crdPower n p := by
  intro J m B
  let x := crdPower n
  let M := aubOdd S (sourceForest n S 2)
  have pos (p : ℕ) (pm : p ∈ J) : 0 < x p := crd_pos n (mem_sdiff.mp pm).1
  have bp : 0 < B := Nat.mul_pos (Nat.two_pow_pos _)
    (Nat.mul_pos (prod_pos fun _ h => pos _ (mem_sdiff.mp h).1)
      (prod_pos fun _ h => pos _ (small (mem_sdiff.mp h).1)))
  have hit := div.trans (prod_dvd_prod_of_subset _ _ (fun p => crdPower n p+1) small)
  obtain ⟨a, eq⟩ := hit
  have split : M * (∏ p ∈ J, (x p+1)) * (∏ p ∈ U, (x p+1)) =
      2^m * (∏ p ∈ J, x p) * ∏ p ∈ U, x p := by
    rw [mul_assoc, mul_assoc (2^m), prod_sdiff sub, prod_sdiff sub]
    exact (crd_range D).2.2.2
  change (∏ p ∈ J, (x p+1)) = 2^v * (∏ p ∈ Z, x p) * a at eq
  have binary : 2^m = 2^v*2^(m-v) := by rw [←pow_add, Nat.add_sub_of_le mv]
  rw [eq, binary, ←prod_sdiff (f := x) small, ←prod_sdiff (f := x) inside] at split
  refine ⟨bp, M*a, ?_⟩
  have nz : 0 < 2^v * (∏ p ∈ Z, x p) :=
    Nat.mul_pos (Nat.two_pow_pos _) (prod_pos fun _ h => pos _ (small (inside h)))
  apply Nat.eq_of_mul_eq_mul_left nz
  unfold B
  unfold x at split ⊢
  simpa only [mul_assoc, mul_left_comm, mul_comm] using split

theorem dgt_coeff (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : b = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (shape : S = crlLabels 53)
    (cap : padicValNat 2 n+1-charge (sourceForest n S 2) 2 ≤ 62) :
    let U := cynH S b ∪ deuBig n S
    ∃ A B : ℕ, 0 < B ∧ B ≤ 2^(if b then 410 else 442) ∧
      A * (∏ p ∈ U, (crdPower n p+1)) = B * ∏ p ∈ U, crdPower n p := by
  intro U
  let J := crdOutside n S \ U
  let V := J \ S
  let v := ∑ q ∈ V, branchCost q
  let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
  have mem : ∀ q, q ∈ V ↔ q ∈ crdOutside n S ∧ q ∉ S ∧ q < 58000 := deu_small n S b
  have extra (p : ℕ) (pm : p ∈ J \ V) : p = 11 ∧ crdPower n p = 121 := by
    obtain ⟨h, miss⟩ := mem_sdiff.mp pm
    have sm : p ∈ S := by
      by_contra out
      exact miss (mem_sdiff.mpr ⟨h, out⟩)
    exact deu_repeated ha h sm
  have few : (J \ V).card ≤ 1 := by
    have sub : J \ V ⊆ {11} := fun _ h => mem_singleton.mpr (extra _ h).1
    exact (card_le_card sub).trans (by decide)
  have low : (∏ p ∈ J \ V, crdPower n p) ≤ 121 := calc
    _ = ∏ _p ∈ J \ V, (121:ℕ) := prod_congr rfl (fun p pm => (extra p pm).2)
    _ = 121^(J \ V).card := prod_const _
    _ ≤ 121^1 := Nat.pow_le_pow_right (by decide) few
    _ = _ := pow_one _
  have inside : b = true → 31 ∈ V := by
    intro on
    exact (mem 31).mpr ⟨(ctn_chain D (hb.mp on)).2.2.1, by rw [shape]; decide, by decide⟩
  have many := dgt_eight D large ha hb shape cap
  obtain ⟨bound, pay⟩ := dgt_spend D mem many
  change v+13 ≤ m at bound
  change m ≤ 62 at cap
  have le : v ≤ 49 := by omega
  have mv : v ≤ m := by omega
  obtain ⟨Z, inc, card, div⟩ := dgt_children D mem pay
  have weight := dgt_weight D shape mem inside inc card
  obtain ⟨bp, A, eq⟩ := dgt_reduce D (deu_sub D b) (show V ⊆ J from sdiff_subset) inc mv div
  exact ⟨A, _, bp, dgt_limit cap le mv low weight, eq⟩

/-- At support 53 the repeated powers together force nine ordinary outside
vertices at or above 58000. The binary exponent need not be prime. -/
theorem dgt_nine (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : b = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (shape : S = crlLabels 53)
    (cap : padicValNat 2 n+1-charge (sourceForest n S 2) 2 ≤ 62) :
    9 ≤ (deuBig n S).card := by
  by_contra! bad
  obtain ⟨A, B, bp, bound, eq⟩ := dgt_coeff D large ha hb shape cap
  have few : (cynH S b ∪ deuBig n S).card ≤ 16 := by
    apply (card_union_le _ _).trans
    rw [cyn_card D]
    split <;> omega
  have upper := dgt_size D large hb bp few eq
  have count : 2^(deuBig n S).card ≤ 256 :=
    Nat.pow_le_pow_right Nat.zero_lt_two (show (deuBig n S).card ≤ 8 by omega)
  apply (dgt_height D large hb shape).not_ge
  exact upper.trans ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 16 bound) _).trans
    ((Nat.pow_le_pow_right (by positivity) count).trans (by split <;> decide)))

#print axioms dgt_limit
#print axioms dgt_spend
#print axioms dgt_children
#print axioms dgt_reduce
#print axioms dgt_coeff
#print axioms dgt_nine

end FiveSeedForest
