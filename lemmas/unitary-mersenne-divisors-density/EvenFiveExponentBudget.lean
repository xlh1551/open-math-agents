import EvenFiveSuccessorBudget
namespace EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

private theorem factor_not_one {a : ℕ} (nz : a≠0) (res : a%8≠1) :
    ∃ p, p.Prime ∧ p∣a ∧ p%8≠1 := by
  by_contra! none
  apply res
  have prod : ∀ a : ℕ, a≠0 → (∀ p, p.Prime → p∣a → p%8=1) → a%8=1 := by
    apply induction_on_primes
    · simp
    · intro _ _; decide
    · intro p b pp ih n all
      have part := all p pp (dvd_mul_right p b)
      have rest := ih (right_ne_zero_of_mul n) (fun q qp qd => all q qp (qd.trans (dvd_mul_left b p)))
      rw [Nat.mul_mod,part,rest]
  exact prod a nz none

/-- Each distinct prime divisor of the Mersenne exponent forces its own
simple prime supplying an odd number of fives to the unitary balance. -/
theorem five_source_for_index {n l : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ s : ℕ, s.Prime ∧ s≠2 ∧ s^2∣n ↔ s=5) (four : 4∣padicValNat 2 n)
    (fp : (2^(2^((padicValNat 2 n).factorization 2))+1).Prime)
    (lp : l.Prime) (hd : l∣2^((padicValNat 2 n).factorization 2)-1) :
    ∃ q∈simple n, q.Prime ∧ q%120=19 ∧ q∣2^l+1 ∧ orderOf (2:ZMod q)=2*l ∧ Odd ((q+1).factorization 5) := by
  let r := (padicValNat 2 n).factorization 2
  let K := 2^r-1
  let F := 2^(2^r)+1
  let C := (2^l+1)/3
  have dm := mersenne_divisors h hs four fp hd
  have lo := Nat.odd_iff.mpr (show l%2=1 by omega)
  have td := (show 3∣2+1 by decide).trans (by simpa only [one_pow] using lo.nat_add_dvd_pow_add_pow 2 1)
  have idC : 2^l+1=3*C := by dsimp [C]; omega
  have eight : 8∣2^l := pow_dvd_pow 2 (by have := lp.two_le; omega : 3≤l)
  have r8 : C%8=3 := by omega
  obtain ⟨q,qp,qC,bad⟩ := factor_not_one (show C≠0 by omega) (show C%8≠1 by omega)
  have qs := qC.trans (show C∣2^l+1 from idC ▸ dvd_mul_left _ _)
  have q2 : q≠2 := by rintro rfl; omega
  have md9 : 2^l%9=2^(l%6)%9 := by
    conv_lhs => rw [←Nat.mod_add_div l 6,pow_add,pow_mul]
    simp [Nat.mul_mod,Nat.pow_mod]
  rw [dm] at md9
  change 2^l%9=2 at md9
  have q3 : q≠3 := by rintro rfl; omega
  have ord := order_at_prime_index qp lp q2 q3 lo qs
  let : Fact q.Prime := ⟨qp⟩
  have sq : IsSquare (-2:ZMod q) := by
    obtain ⟨u,lu⟩ := lo
    have eq := (ZMod.natCast_eq_zero_iff _ _).mpr qs
    push_cast at eq
    refine ⟨(2:ZMod q)^(u+1),?_⟩
    rw [←pow_two,←pow_mul,show (u+1)*2=l+1 by omega,pow_succ]
    linear_combination -2*eq
  have tr := FiniteField.isSquare_neg_two_iff.mp sq
  rw [ZMod.card] at tr
  have oddQ := Nat.odd_iff.mp (qp.odd_of_ne_two q2)
  have q8 : q%8=3 := by omega
  have rp : r≠0 := by have b := (EvenFiveCompanion.prime_index_filter h hs four fp).1; change ¬2∣r at b; omega
  have pos := Nat.two_pow_pos r
  have ko := Nat.odd_iff.mpr (show K%2=1 by dsimp [K]; have := dvd_pow_self 2 rp; omega)
  have base := OddFiveSeeds.odd_divisor_seed (b:=2) ko (show l∣K from hd)
  have idF : F+1=2*(2^K+1) := by
    dsimp [F,K]
    conv_lhs => lhs; lhs; rw [show 2^r=2^r-1+1 by omega,pow_succ]
    ring
  have qF := qs.trans (base.trans (show 2^K+1∣F+1 from idF ▸ dvd_mul_left _ _))
  obtain ⟨p,_,pp,pr,pf,pd,_⟩ := EvenFiveCompanion.companion h hs four
  have same : p=F := (Nat.prime_dvd_prime_iff_eq pp fp).mp pf
  subst p
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨s1,s2,_⟩ := facts hP (hK5 _) E
  have fm := s2 F fp (by omega) (by simp only [Finset.mem_singleton]; omega) pd
  have qm := s1 q qp q2 (by simp only [Finset.mem_singleton]; omega) F fm qF
  obtain ⟨qres,par⟩ := source_parity h hs pr fp pd qm q3 (by omega)
  have val : (q+1).factorization 2=2 := by
    have a := (Nat.prime_two.pow_dvd_iff_le_factorization (n:=q+1) (k:=2) (Nat.succ_ne_zero q)).mp (by change 4∣q+1; omega)
    have b : ¬3≤(q+1).factorization 2 := fun more => (show ¬8∣q+1 by omega)
      ((Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mpr more)
    omega
  rw [val] at par
  have five := Nat.odd_iff.mpr (show (q+1).factorization 5%2=1 by have := Nat.odd_iff.mp par; omega)
  have div5 : 5∣q+1 := by
    by_contra no
    rw [Nat.factorization_eq_zero_of_not_dvd no] at five
    exact (by decide : ¬Odd 0) five
  exact ⟨q,qm,qp,by omega,qs,ord,five⟩

theorem five_exponent_budget {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ s : ℕ, s.Prime ∧ s≠2 ∧ s^2∣n ↔ s=5) (four : 4∣padicValNat 2 n)
    (fp : (2^(2^((padicValNat 2 n).factorization 2))+1).Prime) :
    (2^((padicValNat 2 n).factorization 2)-1).primeFactors.card ≤ n.factorization 5 := by
  classical
  let D := 2^((padicValNat 2 n).factorization 2)-1
  let B := (simple n).filter (fun q => Odd ((q+1).factorization 5))
  have pick (l : ℕ) (mem : l∈D.primeFactors) :=
    five_source_for_index h hs four fp (Nat.prime_of_mem_primeFactors mem) (Nat.dvd_of_mem_primeFactors mem)
  let f (l : ℕ) := if hl : l∈D.primeFactors then (pick l hl).choose else 0
  have spec {l : ℕ} (hl : l∈D.primeFactors) : f l∈B ∧ orderOf (2:ZMod (f l))=2*l := by
    have val : f l=(pick l hl).choose := dif_pos hl
    rw [val]
    obtain ⟨sm,_,_,_,ord,odd⟩ := (pick l hl).choose_spec
    exact ⟨Finset.mem_filter.mpr ⟨sm,odd⟩,ord⟩
  have num : D.primeFactors.card≤B.card := by
    apply Finset.card_le_card_of_injOn f (fun _ hl => (spec hl).1)
    intro a ha b hb eq
    have one := (spec ha).2
    have two := (spec hb).2
    rw [eq] at one
    omega
  have weight : B.card ≤ ∑q∈B,(q+1).factorization 5 := by
    calc B.card = ∑q∈B, (1:ℕ) := by simp
         _ ≤ _ := Finset.sum_le_sum (fun q hq => by
           have hv := Nat.odd_iff.mp (Finset.mem_filter.mp (show q∈B from hq)).2
           omega)
  refine num.trans (weight.trans ?_)
  rw [←five_accounting h hs four]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
  exact fun _ _ _ => Nat.zero_le _

#print axioms five_source_for_index
#print axioms five_exponent_budget
end EvenFiveSource
