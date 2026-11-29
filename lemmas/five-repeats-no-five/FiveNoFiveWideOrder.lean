import FiveNoFiveSourceOrder

namespace FiveNoFive

private theorem large_factor_of_index {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (da : d ∣ padicValNat 2 n) (notSeven : ¬d ∣ 7) :
    ∃ p, p.Prime ∧ p ∣ d ∧ 1543 ≤ p := by
  have ne : d ≠ 1 := fun h => notSeven (h ▸ one_dvd 7)
  have prime := Nat.minFac_prime ne
  have root := Nat.minFac_dvd d
  by_cases lo : d.minFac < 1543
  · have eq := small_prime_index D prime (root.trans da) lo
    obtain ⟨k,hk⟩ := (show 7 ∣ d from eq ▸ root)
    have kd : k ∣ d := hk ▸ dvd_mul_left _ _
    have one : k ≠ 1 := by rintro rfl; exact notSeven (by simp [hk])
    have kp := Nat.minFac_prime one
    have div := Nat.minFac_dvd k
    refine ⟨k.minFac,kp,div.trans kd,?_⟩
    by_contra! small
    have seven := small_prime_index D kp ((div.trans kd).trans da) small
    have k7 : 7 ∣ k := seven ▸ div
    exact additionalIndex49 D ((show 49 ∣ d from hk ▸ Nat.mul_dvd_mul_left 7 k7).trans da)
  · exact ⟨d.minFac, prime, root, by omega⟩

/-- Below six times 1543 squared, a large binary prime has an explicit
large prime index p, and its order divides 7*p. -/
theorem wide_order_witness {n q : ℕ} {S : Finset ℕ} (D : Data n S)
    (qp : q.Prime) (q2 : q ≠ 2) (q3 : q ≠ 3) (q43 : q ≠ 43)
    (small : q ≤ 6*1543^2) (hit : q ∣ 2 ^ (padicValNat 2 n) + 1) :
    ∃ p t, p.Prime ∧ p ∣ padicValNat 2 n ∧ 1543 ≤ p ∧ 0 < t ∧
      q = 6*t*p+1 ∧ q ∣ 2^(7*p)+1 := by
  let d := orderOf (-2 : ZMod q)
  have a := D.residue
  have od : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  have da : d ∣ padicValNat 2 n := index_order od hit
  have notSeven : ¬d ∣ 7 := by
    intro div
    have pow7 : (-2 : ZMod q) ^ 7 = 1 := orderOf_dvd_iff_pow_eq_one.mp div
    have qr : q ∣ 129 := (ZMod.natCast_eq_zero_iff _ _).mp (by norm_num at pow7 ⊢; linear_combination -pow7)
    change q ∣ 3 * 43 at qr
    rcases qp.dvd_mul.mp qr with r|r
    · exact q3 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_three).mp r)
    · exact q43 ((Nat.prime_dvd_prime_iff_eq qp (by norm_num1)).mp r)
  obtain ⟨p,pp,pd,large⟩ := large_factor_of_index D da notSeven
  obtain ⟨v,hv⟩ := pd
  have vd : v ∣ d := hv ▸ dvd_mul_left _ _
  obtain ⟨k,hk⟩ := binary_six_order D qp q2 q3 hit
  change q-1=6*d*k at hk
  have pos := qp.two_le
  have dp := Nat.pos_of_dvd_of_pos da (show 0 < padicValNat 2 n by omega)
  have vp := Nat.pos_of_dvd_of_pos vd dp
  have kp : 0 < k := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hk; omega
  have dk := Nat.mul_le_mul_left (6*d) kp
  rw [Nat.mul_one, ← hk] at dk
  have vsmall : v < 1543 := by
    by_contra! hi
    have bad := Nat.mul_le_mul large hi
    rw [← hv] at bad
    omega
  have div := small_divisor_index D (vd.trans da) vsmall
  have sevenP : d ∣ 7*p := by simpa [hv,Nat.mul_comm] using Nat.mul_dvd_mul_left p div
  have oddP := od.of_dvd_nat ((show p ∣ d from hv ▸ dvd_mul_right _ _).trans da)
  have exp : Odd (7*p) := (by decide : Odd 7).mul oddP
  have pow : (-2 : ZMod q) ^ (7*p) = 1 := orderOf_dvd_iff_pow_eq_one.mp sevenP
  rw [exp.neg_pow] at pow
  have qhit : q ∣ 2^(7*p)+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; linear_combination -pow)
  refine ⟨p,v*k,pp,(show p ∣ d from hv ▸ dvd_mul_right _ _).trans da,large,Nat.mul_pos vp kp,?_,qhit⟩
  calc q = (q-1)+1 := by omega
       _ = 6*(v*k)*p+1 := by rw [hk,hv]; ring
end FiveNoFive
#print axioms FiveNoFive.wide_order_witness
