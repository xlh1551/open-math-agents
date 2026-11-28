import EvenFiveSourceCutoff
namespace EvenFiveSource

/-- A prime Fermat core forces a large five-source even for Mersenne
exponents with a single prime divisor. -/
theorem large_source {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ s : ℕ, s.Prime ∧ s≠2 ∧ s^2∣n ↔ s=5) (four : 4∣padicValNat 2 n)
    (fp : (2^(2^((padicValNat 2 n).factorization 2))+1).Prime) :
    let r := (padicValNat 2 n).factorization 2
    ∃ q∈simple n, q%120=19 ∧ max 61819 (36*r.minFac+7)≤q ∧ Odd ((q+1).factorization 5) ∧
      6*q∣(2^(2^r)+1)+1 ∧
      ∃ s∈simple n, s≠q ∧ s%60=19 ∧ Odd ((s+1).factorization 5) := by
  let r := (padicValNat 2 n).factorization 2
  obtain ⟨q,qm,qr,q5,q6,rest⟩ := fermat_source_pair h hs four fp
  obtain ⟨hP,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup h hs
  have qp := (hP q qm).1
  have qd := (dvd_mul_left q 6).trans q6
  have odd : Odd r := Nat.not_even_iff_odd.mp (fun ev => (EvenFiveCompanion.prime_index_filter h hs four fp).1 (even_iff_two_dvd.mp ev))
  obtain ⟨w,l,wp,wr,lp,l2,l3,first,second,ord,_⟩ := index_chain qp qr odd qd
  have pos := Nat.two_pow_pos r
  have pow := orderOf_dvd_iff_pow_eq_one.mp ord
  have ld : l∣2^r-1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
    rw [Nat.cast_sub (show 1≤2^r from pos)]
    push_cast
    exact sub_eq_zero.mpr pow)
  have lr := mersenne_divisors h hs four fp ld
  have w3 : w≠3 := fun eq => (EvenFiveCompanion.prime_index_filter h hs four fp).2 (eq ▸ wr)
  have w2 : w≠2 := fun eq => odd.not_two_dvd_nat (eq ▸ wr)
  have co : (6:ℕ).Coprime w := (wp.coprime_iff_not_dvd.mpr (by
    intro dv
    rcases wp.dvd_mul.mp (show w∣2*3 from dv) with d|d
    · exact w2 ((Nat.prime_dvd_prime_iff_eq wp Nat.prime_two).mp d)
    · exact w3 ((Nat.prime_dvd_prime_iff_eq wp Nat.prime_three).mp d))).symm
  have wl : w∣l-1 := (dvd_mul_left w 2).trans first
  have sixth := co.mul_dvd_of_dvd_of_dvd (show 6∣l-1 by omega) wl
  have lpos : 0<l-1 := by have := lp.two_le; omega
  have qpos : 0<q-1 := by have := qp.two_le; omega
  have a := Nat.le_of_dvd lpos sixth
  have b := Nat.le_of_dvd qpos second
  have mv := Nat.minFac_le_of_dvd wp.two_le wr
  have num := cutoff h hs four fp qp qr qd
  exact ⟨q,qm,qr,max_le num (show 36*r.minFac+7≤q by omega),q5,q6,rest⟩

#print axioms large_source
end EvenFiveSource
