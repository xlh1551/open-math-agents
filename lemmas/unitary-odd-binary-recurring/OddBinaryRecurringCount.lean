import OddBinaryRecurringOrders
namespace OddBinaryIndices
open OddBinarySources FourEightSupplier

noncomputable def repeatedCount (n : ℕ) : ℕ := by
  classical
  exact ((binaryIndices n).filter repeatedIndex).card

def nineCount (m : ℕ) := ∑ r∈m.primeFactors.filter (fun s => s%9≠1), (m.factorization r+1)/3

private theorem repeated_not_double {d : ℕ} (hit : repeatedIndex d) : ¬doubleIndex d := by
  obtain ⟨r,k,_,_,rp,kp,rfl,_,_⟩ := hit
  intro good
  have := ((Nat.squarefree_pow_iff rp.ne_one (Nat.succ_ne_zero k)).mp good.2.1).2
  omega

section
variable {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (mo : Odd (padicValNat 2 n))
include h hs mo

theorem nine_count_le : nineCount (padicValNat 2 n) ≤ repeatedCount n := by
  classical
  let m := padicValNat 2 n
  let P := m.primeFactors.filter (fun s => s%9≠1)
  let U := P.sigma (fun r => Finset.range ((m.factorization r+1)/3))
  let A := (binaryIndices n).filter repeatedIndex
  let f (i : Σ _ : ℕ, ℕ) := i.1^(3*i.2+2)
  have mp : m≠0 := by have := Nat.odd_iff.mp mo;dsimp [m];omega
  have info {i : Σ _ : ℕ, ℕ} (hi : i∈U) : i.1.Prime ∧ i.1∣m ∧ i.1%9≠1 ∧ 3*i.2+2≤m.factorization i.1 := by
    obtain ⟨mem,bound⟩ := Finset.mem_sigma.mp hi
    obtain ⟨pm,rem⟩ := Finset.mem_filter.mp mem
    have := Finset.mem_range.mp bound
    exact ⟨Nat.prime_of_mem_primeFactors pm,Nat.dvd_of_mem_primeFactors pm,rem,by omega⟩
  have card : U.card≤A.card := by
    apply Finset.card_le_card_of_injOn f
    · rintro ⟨r,j⟩ hi
      obtain ⟨rp,rm,other,le⟩ := info hi
      change r.Prime at rp
      change r∣m at rm
      change r%9≠1 at other
      change 3*j+2≤m.factorization r at le
      have div := (rp.pow_dvd_iff_le_factorization mp).mpr le
      have gt := one_lt_pow₀ rp.one_lt (show 3*j+2≠0 by omega)
      have six := all_one_mod_six h hs mo rm
      have hit : repeatedIndex (r^(3*j+2)) := by
        rcases (show r%18=7 ∨ r%18=13 by omega) with seven|thirteen
        · exact ⟨r,3*j+1,⟨19,18,7,3,1⟩,by decide +kernel,rp,by omega,rfl,seven,by change (3*j+1)%3=1;omega⟩
        · exact ⟨r,3*j+1,⟨19,18,13,3,1⟩,by decide +kernel,rp,by omega,rfl,thirteen,by change (3*j+1)%3=1;omega⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne_of_gt gt,Nat.mem_divisors.mpr ⟨div,mp⟩⟩,hit⟩
    · rintro ⟨r,j⟩ a ⟨s,k⟩ b eq
      have rp := (info a).1
      have sp := (info b).1
      change r.Prime at rp
      change s.Prime at sp
      change r^(3*j+2)=s^(3*k+2) at eq
      have divides : r∣s^(3*k+2) := eq ▸ dvd_pow_self r (by omega)
      have same := (Nat.prime_dvd_prime_iff_eq rp sp).mp (rp.dvd_of_dvd_pow divides)
      subst s
      have := (pow_right_inj₀ rp.pos rp.ne_one).mp eq
      have jk : j=k := by omega
      subst k
      rfl
  simpa [nineCount,U,P,A,Finset.card_sigma,repeatedCount] using card

theorem enhanced_binary_count : binaryWeight n+repeatedCount n ≤ (largeBinary n).card := by
  classical
  let m := padicValNat 2 n
  let F (p : ℕ) := orderOf (2:ZMod p)/2
  let fiber (d : ℕ) := (largeBinary n).filter (fun p => F p=d)
  have member {p d : ℕ} (mem : p∈largeBinary n) (ord : orderOf (2:ZMod p)=2*d) : p∈fiber d :=
    Finset.mem_filter.mpr ⟨mem,by dsimp [F];rw [ord];omega⟩
  let cost (d : ℕ) := 1+(if doubleIndex d then 1 else 0)+(if repeatedIndex d then 1 else 0)
  have cap (d : ℕ) (dm : d∈binaryIndices n) : cost d≤(fiber d).card := by
    obtain ⟨ne,md⟩ := Finset.mem_erase.mp dm
    have dd := Nat.dvd_of_mem_divisors md
    have pos := Nat.pos_of_dvd_of_pos dd (show 0<padicValNat 2 n by have := Nat.odd_iff.mp mo;omega)
    have pair (hit : doubleIndex d ∨ repeatedIndex d) : 1<(fiber d).card := by
      have a := hit.elim (two_large_of_double h hs mo (fun _ => below_four_million h hs mo) dd) (repeated_pair h hs mo dd)
      obtain ⟨p,q,ne,pm,qm,po,qo⟩ := a
      exact Finset.one_lt_card.mpr ⟨p,member pm po,q,member qm qo,ne⟩
    by_cases rep : repeatedIndex d
    · simpa [cost,rep,repeated_not_double rep] using (show 2≤(fiber d).card from pair (Or.inr rep))
    by_cases doub : doubleIndex d
    · simpa [cost,rep,doub] using (show 2≤(fiber d).card from pair (Or.inl doub))
    obtain ⟨p,pm,po⟩ := large_at_every_index h hs mo dd (by omega)
    simpa [cost,rep,doub] using (Finset.card_pos.mpr ⟨p,member pm po⟩ : 0<(fiber d).card)
  have eq : (m.divisors.filter doubleIndex)=(binaryIndices n).filter doubleIndex := by
    ext d
    simp only [binaryIndices,Finset.mem_filter,Finset.mem_erase]
    exact ⟨fun ⟨mem,hi⟩ => ⟨⟨ne_of_gt hi.1,mem⟩,hi⟩,fun ⟨⟨_,mem⟩,hi⟩ => ⟨mem,hi⟩⟩
  calc
    binaryWeight n+repeatedCount n = ∑ d∈binaryIndices n,cost d := by
      change (binaryIndices n).card+(m.divisors.filter doubleIndex).card+((binaryIndices n).filter repeatedIndex).card=_
      rw [eq]
      simp only [cost,Finset.sum_add_distrib,Finset.card_filter,Finset.sum_const,smul_eq_mul,mul_one]
    _ ≤ ∑d∈binaryIndices n,(fiber d).card := Finset.sum_le_sum cap
    _ = ((largeBinary n).filter (fun p => F p∈binaryIndices n)).card := Finset.sum_card_fiberwise_eq_card_filter _ _ _
    _ ≤ _ := Finset.card_le_card (Finset.filter_subset ..)
end
end OddBinaryIndices
