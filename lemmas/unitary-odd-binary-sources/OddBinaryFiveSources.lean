import FourEightJointSources
import FermatExponentialBudget
namespace OddBinarySources
open FourEightSupplier FermatSquarefree EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)
theorem five_accounting_of_coprime {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ s : ℕ, s.Prime ∧ s≠2 ∧ s^2∣n ↔ s=5) (no5 : ¬5∣2^(padicValNat 2 n)+1) :
    ∑ q∈simple n, (q+1).factorization 5 = n.factorization 5 := by
  have eq := prod_eq_two_mul h
  have sum := congrArg (fun a : ℕ => a.factorization 5) eq
  change (∏ q∈n.primeFactors, (1+q^n.factorization q)).factorization 5 =
    (2*n).factorization 5 at sum
  rw [Nat.factorization_prod (fun p _ => by positivity),Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide) h.2.ne',Finsupp.add_apply] at sum
  have f2 : (2:ℕ).factorization 5=0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [f2,zero_add] at sum
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  have fiveD := (show 5∣5^2 by decide).trans (((hs 5).mpr rfl).2.2)
  have five := Nat.mem_primeFactors.mpr ⟨Nat.prime_five,fiveD,h.2.ne'⟩
  have e0 : 0<n.factorization 5 := Nat.prime_five.factorization_pos_of_dvd h.2.ne' fiveD
  have t0 : (1+2^n.factorization 2).factorization 5=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    rwa [Nat.factorization_def n Nat.prime_two,Nat.add_comm]
  have f0 : (1+5^n.factorization 5).factorization 5=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have := dvd_pow_self 5 e0.ne'
    omega
  let g := fun q => (1+q^n.factorization q).factorization 5
  change ∑q∈n.primeFactors, g q = _ at sum
  rw [←Finset.add_sum_erase _ g two] at sum
  have fm : 5∈n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by decide,five⟩
  rw [←Finset.add_sum_erase _ g fm] at sum
  change g 2=0 at t0
  change g 5=0 at f0
  rw [t0,f0,zero_add,zero_add] at sum
  have setEq : simple n = (n.primeFactors.erase 2).erase 5 := by
    ext q; simp [simple,and_comm]
  rw [setEq]
  refine (Finset.sum_congr rfl ?_).trans sum
  intro q hh
  obtain ⟨not5,mem⟩ := Finset.mem_erase.mp hh
  obtain ⟨not2,mem⟩ := Finset.mem_erase.mp mem
  obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp mem
  have pos := qp.factorization_pos_of_dvd h.2.ne' qd
  have small : n.factorization q=1 := by
    by_contra ne
    exact not5 ((hs q).mp ⟨qp,not2,(qp.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩)
  simp only [g,small,pow_one,Nat.add_comm 1]

theorem five_absent {m : ℕ} (mo : Odd m) : ¬5∣2^m+1 := by
  have val : 2^m ≡ 2^(m%4) [MOD 5] := by
    conv_lhs => rw [←Nat.mod_add_div m 4,pow_add,pow_mul]
    simpa only [one_pow,mul_one] using (Nat.ModEq.refl (2^(m%4))).mul ((show 2^4 ≡ 1 [MOD 5] by decide).pow (m/4))
  have bits := Nat.odd_iff.mp mo
  rcases (show m%4=1 ∨ m%4=3 by omega) with eq|eq <;> rw [eq] at val <;> simp only [Nat.ModEq] at val <;> omega

theorem odd_core {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (mo : Odd (padicValNat 2 n)) : Core n (padicValNat 2 n) := by
  let m := padicValNat 2 n
  have bit := Nat.odd_iff.mp mo
  have pair := (EvenFiveOrders.squarefree_pair h hs (j:=m) (k:=1) (by simp [m]) (by decide) (by dsimp [m];omega)).1
  have sq : Squarefree (2^m+1) := pair.squarefree_of_dvd (dvd_mul_right _ _)
  have no5 : ¬5∣2^m+1 := five_absent mo
  have seed3 : 3∣2^m+1 := by simpa only [one_pow] using mo.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨hp,_,E⟩ := setup h hs
  obtain ⟨_,root,_,sep,_,_,_,_⟩ := facts hp (hK5 _) E
  have forbidden {p : ℕ} (mem : p∈simple n) : ¬3∣p+1 := sep 3 Nat.prime_three (by decide) (by decide) seed3 p mem
  refine ⟨mo,sq,?_,(five_accounting_of_coprime h hs no5).symm,?_⟩
  · intro q d big dv qp qb
    have qs := qb.trans (block_dvd (by omega : 0<d))
    have od := mo.of_dvd_nat dv
    have seed := qs.trans (OddFiveSeeds.odd_divisor_seed (b:=2) mo dv)
    have q5 : q≠5 := fun eq => no5 (eq ▸ seed)
    have q2 : q≠2 := by rintro rfl; have := dvd_pow_self 2 (show d≠0 by omega); omega
    have ord := block_order qp qb dv mo sq
    have q3 : q≠3 := by
      rintro rfl
      have small : orderOf (2:ZMod 3)∣2 := orderOf_dvd_of_pow_eq_one (by decide)
      rw [ord] at small
      have := Nat.le_of_dvd (by decide : 0<2) small
      omega
    let : Fact q.Prime := ⟨qp⟩
    obtain ⟨u,du⟩ := od
    have square : IsSquare (-2:ZMod q) := by
      have eq := (ZMod.natCast_eq_zero_iff _ _).mpr qs
      push_cast at eq
      refine ⟨(2:ZMod q)^(u+1),?_⟩
      rw [←pow_two,←pow_mul,show (u+1)*2=d+1 by omega,pow_succ]
      linear_combination -2*eq
    have mod := FiniteField.isSquare_neg_two_iff.mp square
    rw [ZMod.card] at mod
    have qo := Nat.odd_iff.mp (qp.odd_of_ne_two q2)
    have qm := root q qp q2 (by simpa using q5) seed
    refine ⟨qm,?_⟩
    by_cases one : q%8=1
    · exact Or.inl one
    have three : q%8=3 := by omega
    have qres : q%3=1 := by
      have n3 : ¬3∣q := fun dv => q3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp dv).symm
      have := forbidden qm
      omega
    have par : Odd ((q+1).factorization 2+(q+1).factorization 5) := by
      apply Nat.not_even_iff_odd.mp
      intro ev
      obtain ⟨s,sm,sr,_⟩ := (UnitarySupplierParity.source_criterion h hs qm qres).mp ev
      exact forbidden sm (by omega)
    have val : (q+1).factorization 2=2 := by
      have a := (Nat.prime_two.pow_dvd_iff_le_factorization (n:=q+1) (k:=2) (Nat.succ_ne_zero q)).mp (by change 4∣q+1;omega)
      have b : ¬3≤(q+1).factorization 2 := fun more => (show ¬8∣q+1 by omega)
        ((Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mpr more)
      omega
    rw [val] at par
    have odd : Odd ((q+1).factorization 5) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp par;omega)
    have five : 5∣q+1 := by
      by_contra miss
      rw [Nat.factorization_eq_zero_of_not_dvd miss] at odd
      exact (by decide : ¬Odd 0) odd
    exact Or.inr ⟨by omega,odd⟩
  · by_contra no
    have od := Nat.not_even_iff_odd.mp no
    have th : 3∣1+5^n.factorization 5 := by
      rw [Nat.add_comm]
      exact (show 3∣5+1 by decide).trans (by simpa only [one_pow] using od.nat_add_dvd_pow_add_pow 5 1)
    exact Nat.prime_three.not_dvd_one ((Nat.coprime_of_squarefree_mul pair) ▸ Nat.dvd_gcd seed3 (by simpa only [Nat.add_comm 1] using th))

theorem odd_exponent_budget {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (mo : Odd (padicValNat 2 n)) :
    2^(padicValNat 2 n).primeFactors.card≤n.factorization 5 := by
  by_cases high : 1<padicValNat 2 n
  · exact exponential_budget (odd_core h hs mo) high
  have eq : padicValNat 2 n=1 := by have := Nat.odd_iff.mp mo;omega
  have two := (Nat.prime_five.pow_dvd_iff_le_factorization h.2.ne').mp (((hs 5).mpr rfl).2.2)
  simpa only [eq,Nat.primeFactors_one,Finset.card_empty,pow_zero] using (show 1≤n.factorization 5 by omega)
end OddBinarySources
