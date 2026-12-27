import DeutziaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B d n q : ℕ} {S U : Finset ℕ} {b : Bool}

/-- A least repeated power has its shift coprime to every remaining
power. Its shift therefore divides the right coefficient. Cancel it before
continuing the induction, so only ordinary vertices cause a squaring. -/
theorem dgt_bound (T : Finset ℕ) (x : ℕ → ℕ)
    (xp : ∀ p ∈ T, 0 < x p) (bp : 0 < B) (count : T.card ≤ d)
    (safe : ∀ q ∈ T, q ∈ S → ∀ p ∈ T, x q ≤ x p → Nat.Coprime (x q+1) (x p))
    (eq : A * (∏ p ∈ T, (x p+1)) = B * ∏ p ∈ T, x p) :
    (∏ p ∈ T \ S, x p) ≤ (d*B)^(2^(T \ S).card-1) := by
  induction T using Finset.strongInductionOn generalizing A B with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with nil|ne
    · simp [nil]
    obtain ⟨q, mq, least⟩ := T.exists_min_image x ne
    have smaller : A*(x q+1)*(∏ p ∈ T.erase q, (x p+1)) =
        B*x q*∏ p ∈ T.erase q, x p := by
      rw [mul_assoc, mul_assoc B, mul_prod_erase T (fun p => x p+1) mq, mul_prod_erase T x mq]
      exact eq
    have step (a c : ℕ) (pos : 0 < c)
        (identity : a * (∏ p ∈ T.erase q, (x p+1)) = c * ∏ p ∈ T.erase q, x p) :
        (∏ p ∈ T.erase q \ S, x p) ≤ (d*c)^(2^(T.erase q \ S).card-1) :=
      ih (T.erase q) (erase_ssubset mq) (fun p m => xp p (mem_of_mem_erase m)) pos
        ((card_le_card (erase_subset q T)).trans count)
        (fun r rm rs p pm => safe r (mem_of_mem_erase rm) rs p (mem_of_mem_erase pm)) identity
    by_cases sm : q ∈ S
    · have co : Nat.Coprime (x q+1) (∏ p ∈ T, x p) :=
        Nat.coprime_prod_right_iff.mpr fun p m => safe q mq sm p m (least p m)
      have hit : x q+1 ∣ B * ∏ p ∈ T, x p := by
        rw [←eq]
        exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun p => x p+1) mq) _
      obtain ⟨c, ec⟩ := co.dvd_of_dvd_mul_right hit
      have cp : 0 < c := Nat.pos_of_ne_zero fun z => by rw [ec, z, mul_zero] at bp; omega
      have le : c*x q ≤ B := by
        rw [ec, mul_comm (x q+1)]
        exact Nat.mul_le_mul_left c (Nat.le_succ _)
      have next : A * (∏ p ∈ T.erase q, (x p+1)) = c*x q * ∏ p ∈ T.erase q, x p := by
        rw [ec, mul_comm A, mul_assoc, mul_assoc (x q+1) c, mul_assoc (x q+1) (c*x q)] at smaller
        exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) smaller
      have stay : T.erase q \ S = T \ S := by
        ext p
        simp only [mem_sdiff, mem_erase]
        exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun e => h.2 (e.symm ▸ sm), h.1⟩, h.2⟩⟩
      have result := step A _ (Nat.mul_pos cp (xp q mq)) next
      rw [stay] at result
      exact result.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left d le) _)
    obtain ⟨lt, _, gap⟩ := crd_min T x bp mq least eq
    have size : x q ≤ d*B := calc
      _ ≤ x q+1 := Nat.le_succ _
      _ ≤ (B-A)*(x q+1) := Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt lt)
      _ ≤ T.card*B := gap
      _ ≤ _ := Nat.mul_le_mul_right _ count
    have sqr : d*(B*x q) ≤ (d*B)^2 := by
      rw [←mul_assoc, sq]
      exact Nat.mul_le_mul_left _ size
    have changeSet : T.erase q \ S = (T \ S).erase q := by
      ext p
      simp only [mem_sdiff, mem_erase, and_assoc]
    have hit : q ∈ T \ S := mem_sdiff.mpr ⟨mq, sm⟩
    have result := step _ _ (Nat.mul_pos bp (xp q mq)) smaller
    rw [changeSet] at result
    let k := ((T \ S).erase q).card
    have power : 2*(2^k-1)+1 = 2^(T \ S).card-1 := by
      rw [←card_erase_add_one hit, pow_succ]
      change 2*(2^k-1)+1 = 2^k*2-1
      have := Nat.two_pow_pos k
      omega
    rw [←mul_prod_erase (T \ S) x hit, ←power, pow_succ', pow_mul]
    exact Nat.mul_le_mul size (result.trans (Nat.pow_le_pow_left sqr _))

theorem dgt_safe (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) (sm : q ∈ cynH S b) :
    ∀ p ∈ cynH S b ∪ deuBig n S, crdPower n q ≤ crdPower n p →
      Nat.Coprime (crdPower n q+1) (crdPower n p) := by
  intro p pm le
  have pr := Nat.prime_of_mem_primeFactors (mem_sdiff.mp (deu_sub D b pm)).1
  apply (pr.coprime_iff_not_dvd.mpr _).symm.pow_right
  rcases mem_union.mp pm with h|h
  · exact crs_avoid D (cyn_tall D large hb sm).1 (cyn_sub S b h)
  obtain ⟨po, out⟩ := mem_sdiff.mp (mem_filter.mp h).1
  obtain ⟨eq, _, res⟩ := crl_plain D po out
  rw [eq] at le
  intro dvd
  have odd := Nat.odd_iff.mp (crd_odd (crd_cover D (cyn_sub S b sm)))
  have both : 2*p ∣ crdPower n q+1 :=
    (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega : p%2 = 1))).mul_dvd_of_dvd_of_dvd
      (by omega) dvd
  have upper := Nat.le_of_dvd (Nat.succ_pos _) both
  have low := pr.two_le
  omega

theorem dgt_size (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (bp : 0 < B) (count : (cynH S b ∪ deuBig n S).card ≤ d)
    (eq : A * (∏ p ∈ cynH S b ∪ deuBig n S, (crdPower n p+1)) =
      B * ∏ p ∈ cynH S b ∪ deuBig n S, crdPower n p) :
    (∏ p ∈ cynH S b, crdPower n p) ≤ (d*B)^(2^(deuBig n S).card) := by
  let H := cynH S b
  let P := deuBig n S
  let x := crdPower n
  have pos (p : ℕ) (pm : p ∈ H ∪ P) : 0 < x p := crd_pos n (deu_sub D b pm)
  have out (p : ℕ) (pm : p ∈ P) : p ∉ S := (mem_sdiff.mp (mem_filter.mp pm).1).2
  have dis : Disjoint H P := disjoint_left.mpr fun p hm pm => out p pm (cyn_sub S b hm)
  have safe (q : ℕ) (qm : q ∈ H ∪ P) (sm : q ∈ S) := dgt_safe D large hb
    ((mem_union.mp qm).resolve_right fun h => out q h sm)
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

#print axioms dgt_bound
#print axioms dgt_safe
#print axioms dgt_size

end FiveSeedForest
