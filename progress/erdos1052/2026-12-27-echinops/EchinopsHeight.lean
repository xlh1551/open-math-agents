import DryasComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B d n q : ℕ} {S U Q : Finset ℕ} {b : Bool}

theorem ecp_size (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (subQ : Q ⊆ deuBig n S) (bp : 0 < B) (count : (cynH S b ∪ Q).card ≤ d)
    (eq : A * (∏ p ∈ cynH S b ∪ Q, (crdPower n p+1)) =
      B * ∏ p ∈ cynH S b ∪ Q, crdPower n p) :
    (∏ p ∈ cynH S b, crdPower n p) ≤ (d*B)^(2^(Q).card) := by
  let H := cynH S b
  let P := Q
  let x := crdPower n
  have subU : H ∪ P ⊆ cynH S b ∪ deuBig n S := union_subset_union (Subset.refl _) subQ
  have pos (p : ℕ) (pm : p ∈ H ∪ P) : 0 < x p := crd_pos n (deu_sub D b (subU pm))
  have out (p : ℕ) (pm : p ∈ P) : p ∉ S := (mem_sdiff.mp (mem_filter.mp (subQ pm)).1).2
  have dis : Disjoint H P := disjoint_left.mpr fun p hm pm => out p pm (cyn_sub S b hm)
  have safe (q : ℕ) (qm : q ∈ H ∪ P) (sm : q ∈ S) :
      ∀ p ∈ H ∪ P, x q ≤ x p → Nat.Coprime (x q+1) (x p) :=
    fun _ pm => dgt_safe D large hb
      ((mem_union.mp qm).resolve_right fun h => out q h sm) _ (subU pm)
  have bound := dgt_bound (H ∪ P) x pos bp count safe eq
  have sub : (H ∪ P) \ S = P := by
    ext p
    constructor
    · intro m
      obtain ⟨pm, miss⟩ := mem_sdiff.mp m
      exact (mem_union.mp pm).resolve_left fun h => miss (cyn_sub S b h)
    intro m
    exact mem_sdiff.mpr ⟨mem_union.mpr (Or.inr m), out p m⟩
  rw [sub] at bound
  have co : Nat.Coprime (∏ p ∈ H, (x p+1)) (∏ p ∈ H, x p) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p pm
    apply Nat.coprime_prod_right_iff.mpr
    intro q qm
    exact (((D.repeated q).mp (cyn_sub S b qm)).1.coprime_iff_not_dvd.mpr
      (crs_avoid D (cyn_tall D large hb pm).1 (cyn_sub S b qm))).symm.pow_right _
  have hit : (∏ p ∈ H, (x p+1)) ∣ B * ∏ p ∈ P, x p := by
    have split : A * ((∏ p ∈ H, (x p+1)) * ∏ p ∈ P, (x p+1)) =
        B * ((∏ p ∈ H, x p) * ∏ p ∈ P, x p) := by
      rw [←prod_union dis, ←prod_union dis]
      exact eq
    apply co.dvd_of_dvd_mul_right
    rw [mul_assoc, mul_comm (∏ p ∈ P, x p), ←split]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have le : B ≤ d*B := by
    have h := (card_le_card (show H ⊆ H ∪ P from subset_union_left)).trans count
    have c : H.card = (if b then 4 else 5) := cyn_card D b
    exact Nat.le_mul_of_pos_left _ (by split at c <;> omega)
  have ppos : 0 < ∏ p ∈ P, x p := prod_pos fun p h => pos p (mem_union.mpr (Or.inr h))
  calc
    _ ≤ ∏ p ∈ H, (x p+1) := prod_le_prod' fun _ _ => Nat.le_succ _
    _ ≤ B * ∏ p ∈ P, x p := Nat.le_of_dvd (Nat.mul_pos bp ppos) hit
    _ ≤ d*B * (d*B)^(2^P.card-1) := Nat.mul_le_mul le bound
    _ = _ := by rw [←pow_succ', Nat.sub_add_cancel (Nat.two_pow_pos P.card)]

/-- A small reduced denominator forces ten primes beyond a second cutoff.
Delete just enough of the smaller ordinary factors to leave at most nine. -/
theorem ecp_ten (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) (shape : S = crlLabels 53)
    (bp : 0 < B) (count : (deuBig n S).card ≤ d+9)
    (small : B * (2^20)^d ≤ 2^207)
    (eq : A * (∏ p ∈ cynH S b ∪ deuBig n S, (crdPower n p+1)) =
      B * ∏ p ∈ cynH S b ∪ deuBig n S, crdPower n p) :
    10 ≤ ((deuBig n S).filter fun p => 2^20 < p).card := by
  let H := cynH S b
  let P := deuBig n S
  let x := crdPower n
  have dis : Disjoint H P := disjoint_left.mpr fun _ hm pm =>
    (mem_sdiff.mp (mem_filter.mp pm).1).2 (cyn_sub S b hm)
  by_contra! few
  have need : P.card - 9 ≤ (P.filter fun p => ¬2^20 < p).card := by
    have split := card_filter_add_card_filter_not (s := P) (fun p : ℕ => 2^20 < p)
    change (P.filter fun p => 2^20 < p).card < 10 at few
    omega
  obtain ⟨Z, sub, size⟩ := exists_subset_card_eq need
  have inc : Z ⊆ P := sub.trans (filter_subset _ _)
  have allZ : Z ⊆ H ∪ P := inc.trans subset_union_right
  let Q := P \ Z
  have cover : H ∪ Q = (H ∪ P) \ Z := by
    ext p
    have miss : p ∈ H → p ∉ Z := fun h z => disjoint_left.mp dis h (inc z)
    simp only [Q, mem_union, mem_sdiff]
    tauto
  have rest : Q.card ≤ 9 := by
    have card : Q.card + Z.card = P.card := card_sdiff_add_card_eq_card inc
    omega
  have total : (H ∪ Q).card ≤ 16 := by
    apply le_trans (card_union_le _ _)
    have card : H.card = (if b then 4 else 5) := cyn_card D b
    split at card <;> omega
  have split : (A * (∏ p ∈ Z, (x p+1))) * (∏ p ∈ H ∪ Q, (x p+1)) =
      (B * (∏ p ∈ Z, x p)) * ∏ p ∈ H ∪ Q, x p := by
    rw [cover, mul_assoc, mul_assoc B, mul_comm (∏ p ∈ Z, (x p+1)), mul_comm (∏ p ∈ Z, x p),
      prod_sdiff allZ, prod_sdiff allZ]
    exact eq
  have pos : 0 < B * ∏ p ∈ Z, x p :=
    Nat.mul_pos bp (prod_pos fun _ pm => crd_pos n (deu_sub D b (allZ pm)))
  have limit : B * (∏ p ∈ Z, x p) ≤ 2^207 := by
    apply le_trans _ small
    apply Nat.mul_le_mul_left
    have sz : Z.card ≤ d := by change P.card ≤ d+9 at count; omega
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2^20) sz)
    rw [←prod_const]
    apply prod_le_prod'
    intro p pm
    obtain ⟨po, out⟩ := mem_sdiff.mp (mem_filter.mp (inc pm)).1
    unfold x
    rw [(crl_plain D po out).1]
    exact le_of_not_gt (mem_filter.mp (sub pm)).2
  have upper := ecp_size D large hb (show Q ⊆ deuBig n S from sdiff_subset) pos total split
  apply (dgt_height D large hb shape).not_ge
  exact upper.trans ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 16 limit) _).trans
    ((Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right Nat.zero_lt_two rest)).trans
      (by split <;> decide)))

#print axioms ecp_size
#print axioms ecp_ten

end FiveSeedForest
