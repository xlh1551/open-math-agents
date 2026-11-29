import UnitaryBridgeParent
import Mathlib.Data.Nat.Factors
namespace OrdinaryDyadicSupport
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

def ordinary (n z : ℕ) := n.primeFactors.filter (fun p => p≠2 ∧ p≠z)
def charges (P : Finset ℕ) (z : ℕ) := P.filter (fun p => z∣p+1)
def below (P : Finset ℕ) (j : ℕ) := P.filter (fun p => p≤2^j+1)

theorem charge_count {n z r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (one : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z) (rp : r.Prime) (r2 : r≠2) :
    (charges (ordinary n z) r).card ≤ n.factorization r := by
  let D := charges (ordinary n z) r
  let f (p : ℕ) := (1+p^n.factorization p).factorization r
  have S := congrArg (fun a : ℕ => a.factorization r) (prod_eq_two_mul h)
  rw [Nat.factorization_prod_apply (fun p _ => by positivity),
    Nat.factorization_mul (by decide) h.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun dv => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp dv)),zero_add] at S
  change ∑p∈n.primeFactors, f p=n.factorization r at S
  have sub : D⊆n.primeFactors := fun p pm => (Finset.mem_filter.mp (Finset.mem_filter.mp pm).1).1
  have positive (p : ℕ) (mem : p∈D) : 1≤f p := by
    obtain ⟨⟨pm,p2,pz⟩,dv⟩ := (Finset.mem_filter.mp mem).imp_left Finset.mem_filter.mp
    have exp := (simple_of_unique_repeated h.2.ne' one).2 _ pm p2 pz
    simp only [f,exp,pow_one,Nat.add_comm 1]
    exact rp.factorization_pos_of_dvd (Nat.succ_ne_zero _) dv
  change D.card≤_
  calc D.card = ∑_p∈D,(1:ℕ) := by simp
       _ ≤ ∑p∈D, f p := Finset.sum_le_sum positive
       _ ≤ ∑p∈n.primeFactors,f p := Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
       _ = n.factorization r := S

/-- Each nonterminal ordinary prime has a smaller ordinary child. Different
parents cannot choose the same child because an ordinary prime occurs once. -/
structure Data (P C : Finset ℕ) : Prop where
  big : ∀p∈P,2<p
  next : ∀p∈P,p∉C → (∃k : ℕ,p+1=2^k) ∨ ∃r∈P, r∣p+1 ∧ 2*r≤p+1
  unique : ∀p∈P, ∀q∈P, ∀r∈P, r∣p+1 → r∣q+1 → p=q

theorem actual {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (one : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z) :
    Data (ordinary n z) (charges (ordinary n z) z) := by
  let P := ordinary n z
  have simple := (simple_of_unique_repeated h.2.ne' one).2
  constructor
  · intro p pm
    obtain ⟨mem,p2,_⟩ := Finset.mem_filter.mp pm
    have := (Nat.prime_of_mem_primeFactors mem).two_le
    omega
  · intro p pm nc
    obtain ⟨mem,p2,pz⟩ := Finset.mem_filter.mp pm
    by_cases two : ∀ r : ℕ, r.Prime → r∣p+1 → r=2
    · exact Or.inl ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero _) (fun {r} pr dv => two r pr dv)⟩
    push Not at two
    obtain ⟨r,rp,rd,r2⟩ := two
    have zfree : r≠z := fun eq => nc (Finset.mem_filter.mpr ⟨pm,eq ▸ rd⟩)
    have pow := simple p mem p2 pz
    have all := Finset.dvd_prod_of_mem (fun q : ℕ => 1+q^n.factorization q) mem
    rw [prod_eq_two_mul h,pow,pow_one,Nat.add_comm 1] at all
    have rn := (rp.dvd_mul.mp (rd.trans all)).resolve_left (fun v => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp v))
    have even := (Nat.prime_of_mem_primeFactors mem).odd_of_ne_two p2
    have twoDiv := (Nat.coprime_two_left.mpr (rp.odd_of_ne_two r2)).mul_dvd_of_dvd_of_dvd
      (even_iff_two_dvd.mp even.add_one) rd
    exact Or.inr ⟨r,Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨rp,rn,h.2.ne'⟩,r2,zfree⟩,rd,
      Nat.le_of_dvd (Nat.succ_pos _) twoDiv⟩
  · intro p pm q qm r rm rd sd
    obtain ⟨mem,r2,rz⟩ := Finset.mem_filter.mp rm
    have bound := charge_count h one (Nat.prime_of_mem_primeFactors mem) r2
    rw [simple r mem r2 rz] at bound
    exact Finset.card_le_one.mp bound p (Finset.mem_filter.mpr ⟨pm,rd⟩) q (Finset.mem_filter.mpr ⟨qm,sd⟩)

theorem dyadic_count {P C : Finset ℕ} (H : Data P C) (j : ℕ) :
    (below P j).card ≤ j*(C.card+j+2) := by
  classical
  induction j with
  | zero =>
    have emp : below P 0=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p pm => by
      obtain ⟨mem,le⟩ := Finset.mem_filter.mp pm
      have := H.big p mem
      omega
    simp [emp]
  | succ j ih =>
    let M := (range (j+3)).image (fun k : ℕ => 2^k-1)
    let B := below P (j+1)
    let A := B \ (C∪M)
    have pick (p : ℕ) (ap : p∈A) : ∃r∈below P j, r∣p+1 := by
      obtain ⟨bp,rest⟩ := mem_sdiff.mp ap
      obtain ⟨pm,le⟩ := mem_filter.mp bp
      have nc : p∉C := fun c => rest (mem_union_left _ c)
      rcases H.next p pm nc with ⟨k,eq⟩|⟨r,rm,rd,small⟩
      · have powle : 2^k ≤ 2^(j+2) := by rw [←eq,pow_succ (2:ℕ) (j+1)];have := Nat.two_pow_pos (j+1);rw [pow_succ] at le;have := Nat.two_pow_pos j;omega
        have kl := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp powle
        exact False.elim (rest (mem_union_right C (Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),by omega⟩)))
      · exact ⟨r,mem_filter.mpr ⟨rm,by rw [pow_succ] at le;omega⟩,rd⟩
    let f (p : ℕ) := if h:p∈A then (pick p h).choose else 0
    have spec (p : ℕ) (h:p∈A) : f p∈below P j ∧ f p∣p+1 := by
      rw [show f p=(pick p h).choose from dif_pos h];exact (pick p h).choose_spec
    have sub (p : ℕ) (ap : p∈A) : p∈P := (mem_filter.mp (mem_sdiff.mp ap).1).1
    have inj : A.card ≤ (below P j).card := by
      apply Finset.card_le_card_of_injOn f (fun p ap => (spec p ap).1)
      intro p ap q aq eq
      exact H.unique p (sub p ap) q (sub q aq) (f p) (mem_filter.mp (spec p ap).1).1
        (spec p ap).2 (eq ▸ (spec q aq).2)
    have cover : B⊆ A∪(C∪M) := fun p bp => by
      by_cases h : p∈C∪M
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨bp,h⟩)
    have sz := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    have ct := Finset.card_union_le C M
    have mt : M.card≤j+3 := (Finset.card_image_le).trans_eq (Finset.card_range _)
    change B.card≤_
    nlinarith only [sz,ct,mt,inj,ih]

#print axioms actual
#print axioms dyadic_count
end OrdinaryDyadicSupport
