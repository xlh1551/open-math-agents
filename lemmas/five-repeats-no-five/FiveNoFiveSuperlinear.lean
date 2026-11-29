import FiveNoFiveOrderGrowth
import Mathlib.Analysis.SpecificLimits.Normed

namespace FiveNoFive
open Finset Filter

theorem odd_le_totient_sq {d : ℕ} (odd : Odd d) : d≤d.totient^2 := by
  induction d using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p r pp ih =>
    have ro := odd.of_dvd_nat (dvd_mul_left r p)
    have po := odd.of_dvd_nat (dvd_mul_right p r)
    have p3 : 3≤p := by have := pp.two_le; have := Nat.odd_iff.mp po;omega
    have i := ih ro
    by_cases dv : p∣r
    · rw [Nat.totient_mul_of_prime_of_dvd pp dv,mul_pow]
      exact Nat.mul_le_mul (by nlinarith : p≤p^2) i
    · rw [Nat.totient_mul_of_prime_of_not_dvd pp dv,mul_pow]
      have pi : p≤(p-1)^2 := by
        have h := Nat.mul_le_mul_right (p-1) (show 2≤p-1 by omega)
        rw [pow_two]
        omega
      exact Nat.mul_le_mul pi i

private theorem exponential_wins (C : ℕ) : ∃M : ℕ, ∀x≥M,4*(C*x^2)^C<2^x := by
  let H : ℕ := 4*C^C
  have asym := isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) (2*C) (by norm_num : (1:ℝ)<2)
  have eps : 0 < 1/((H:ℝ)+1) := by positivity
  obtain ⟨M,cut⟩ := eventually_atTop.1 (asym.def eps)
  refine ⟨max M 1,?_⟩
  intro x hx
  have realBound := cut x (le_trans (le_max_left ..) hx)
  simp only [Real.norm_eq_abs,abs_pow,abs_of_nonneg (Nat.cast_nonneg x : (0:ℝ)≤x),abs_of_pos (by norm_num : (0:ℝ)<2)] at realBound
  have key : ((H:ℝ)+1)*(x:ℝ)^(2*C) ≤ 2^x := by
    have pos : (0:ℝ)<H+1 := by positivity
    rw [one_div,←div_eq_inv_mul,le_div_iff₀ pos] at realBound
    simpa only [mul_comm] using realBound
  have posx : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
  have addPos : (0:ℝ)<(x:ℝ)^(2*C) := pow_pos posx _
  have strict : (H:ℝ)*(x:ℝ)^(2*C) < 2^x := by nlinarith
  have natBound : H*x^(2*C)<2^x := by exact_mod_cast strict
  simpa only [H,mul_pow,←pow_mul,Nat.mul_assoc] using natBound

private theorem squarefree_progression_cap {N C stride : ℕ} (sq : Squarefree N) (pos : 0<stride)
    (bounded : ∀q∈N.primeFactors,q≤C*stride) (step : ∀q∈N.primeFactors,stride∣q-1) :
    N≤(C*stride)^C := by
  let code (q : ℕ) := (q-1)/stride
  have recover (q : ℕ) (m : q∈N.primeFactors) : q=code q*stride+1 := by
    have eq := Nat.div_mul_cancel (step q m)
    change code q*stride=q-1 at eq
    have := (Nat.prime_of_mem_primeFactors m).two_le
    omega
  have count : N.primeFactors.card≤(range C).card := by
    apply card_le_card_of_injOn code
    · intro q m
      apply mem_range.mpr
      by_contra! big
      have low := Nat.mul_le_mul_right stride big
      have eq := recover q m
      have up := bounded q m
      omega
    · intro q qm r rm eq
      exact (recover q qm).trans ((congrArg (fun k => k*stride+1) eq).trans (recover r rm).symm)
  rw [card_range] at count
  by_cases unit : C=0
  · subst C
    have empty := card_eq_zero.mp (show N.primeFactors.card=0 by omega)
    rw [←Nat.prod_primeFactors_of_squarefree sq,empty];simp
  calc N = ∏q∈N.primeFactors,q := (Nat.prod_primeFactors_of_squarefree sq).symm
       _ ≤ ∏_q∈N.primeFactors,C*stride := prod_le_prod' bounded
       _ = (C*stride)^N.primeFactors.card := by simp
       _ ≤ _ := Nat.pow_le_pow_right (Nat.mul_pos (by omega) pos) count

theorem binary_factor_from_size {a d C : ℕ} (odd : Odd a) (square : Squarefree (2^a+1))
    (dd : d∣a) (hi : 0<d) (mass : 4*(C*d)^C < 2^d.totient) :
    ∃q : ℕ, q.Prime ∧ q≠2 ∧ C*d<q ∧ q∣2^a+1 ∧ orderOf (2:ZMod q)=2*d := by
  have seedDv := (FermatSquarefree.block_dvd (by omega : 0<d)).trans (OddFiveSeeds.odd_divisor_seed (b:=2) odd dd)
  have sq := square.squarefree_of_dvd seedDv
  have facts (q : ℕ) (m : q∈(FermatSquarefree.block d).primeFactors) :
      q.Prime ∧ q≠2 ∧ q∣2^a+1 ∧ orderOf (2:ZMod q)=2*d ∧ d∣q-1 := by
    obtain ⟨qp,qv,_⟩ := Nat.mem_primeFactors.mp m
    have hit := qv.trans seedDv
    have q2 : q≠2 := by
      rintro rfl
      have a0 : a≠0 := by obtain ⟨k,hk⟩ := odd;omega
      have := dvd_pow_self 2 a0
      omega
    have ord := FermatSquarefree.block_order qp qv dd odd square
    have dv := MultiRepeat.pred_multiple qp (by omega : 0<2*d) ord
    exact ⟨qp,q2,hit,ord,(dvd_mul_left d 2).trans dv⟩
  by_contra! no
  have bounded (q : ℕ) (m : q∈(FermatSquarefree.block d).primeFactors) : q≤C*d := by
    obtain ⟨qp,q2,hit,ord,_⟩ := facts q m
    by_contra! big
    exact no q qp q2 big hit ord
  have cap := squarefree_progression_cap sq (by omega : 0<d) bounded (fun q m => (facts q m).2.2.2.2)
  exact mass.not_ge ((binary_block_lower (odd.of_dvd_nat dd) hi).trans (Nat.mul_le_mul_left 4 cap))

theorem squarefree_binary_order_ratio (C : ℕ) :
    ∃A : ℕ, ∀{a d : ℕ}, Odd a → Squarefree (2^a+1) → d∣a → A<d →
      ∃q : ℕ, q.Prime ∧ q≠2 ∧ C*d<q ∧ q∣2^a+1 ∧ orderOf (2:ZMod q)=2*d := by
  obtain ⟨M,large⟩ := exponential_wins C
  refine ⟨max 3 (M^2),?_⟩
  intro a d odd square dd h
  have hi : 3<d := (le_max_left ..).trans_lt h
  have od := odd.of_dvd_nat dd
  have scale := odd_le_totient_sq od
  have ready : M≤d.totient := by
    by_contra! small
    have b := Nat.pow_le_pow_left small.le 2
    have a := le_max_right 3 (M^2)
    omega
  apply binary_factor_from_size odd square dd (by omega)
  have maxprod := Nat.pow_le_pow_left (Nat.mul_le_mul_left C scale) C
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 4 maxprod) (large d.totient ready)

theorem arbitrarily_large_order_ratio (C : ℕ) :
    ∃A : ℕ, ∀{n d : ℕ} {S : Finset ℕ}, Data n S → d∣padicValNat 2 n → A<d →
      ∃q∈ordinary n S, C*d<q ∧ q∣2^(padicValNat 2 n)+1 ∧ orderOf (2:ZMod q)=2*d := by
  obtain ⟨A,works⟩ := squarefree_binary_order_ratio C
  refine ⟨A,?_⟩
  intro n d S D dd hi
  have res := D.residue
  have od : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  obtain ⟨q,qp,q2,gt,hit,ord⟩ := works od (seed_squarefree D) dd hi
  have qn := to_n qp q2 (hit.trans (seed D))
  have ns := fun qs => repeated_avoids_seed D qs hit
  exact ⟨q,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,qn,D.perfect.2.ne'⟩,q2,ns⟩,gt,hit,ord⟩

end FiveNoFive
#print axioms FiveNoFive.odd_le_totient_sq
#print axioms FiveNoFive.arbitrarily_large_order_ratio

#print axioms FiveNoFive.squarefree_binary_order_ratio
