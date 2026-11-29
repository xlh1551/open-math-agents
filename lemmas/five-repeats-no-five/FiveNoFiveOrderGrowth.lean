import FiveCyclotomicMass
import FiveNoFiveDivisorMilestone
namespace FiveNoFive
open Finset FermatSquarefree Polynomial

theorem binary_block_lower {d : ℕ} (od : Odd d) (hi : 0<d) : 2^d.totient≤4*block d := by
  have h := FiveCyclotomicMass.eval_two_lower (2*d) (by omega)
  rw [Nat.totient_two_mul_of_odd od] at h
  have eq := eval_intCast_map (Int.castRingHom ℚ) (cyclotomic (2*d) ℤ) (2:ℤ)
  have val : (block d : ℚ)=(cyclotomic (2*d) ℚ).eval 2 := by
    dsimp [block]
    rw [←Int.cast_natCast (R:=ℚ),Int.natAbs_of_nonneg (cyclotomic_pos' _ (by decide : (1:ℤ)<2)).le]
    simpa [map_cyclotomic_int] using eq.symm
  rw [←val] at h
  exact_mod_cast h

theorem multiplicative_order_growth {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (dd : d∣padicValNat 2 n) (hi : 3<d) :
    ∃q∈ordinary n S, q∣2^(padicValNat 2 n)+1 ∧ orderOf (2:ZMod q)=2*d ∧
      6*d*(d.totient-2)≤(q-1)*(q.log2+1) := by
  classical
  let B := block d
  let F := B.primeFactors
  have res := D.residue
  have od : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  have seedDv := (block_dvd (by omega : 0<d)).trans (binary_lift D dd)
  have sq := (seed_squarefree D).squarefree_of_dvd seedDv
  have prof (q : ℕ) (m : q∈F) : q∈ordinary n S ∧ q∣2^(padicValNat 2 n)+1 ∧
      orderOf (2:ZMod q)=2*d ∧ 6*d∣q-1 := by
    obtain ⟨qp,bq,_⟩ := Nat.mem_primeFactors.mp m
    have hit := bq.trans seedDv
    have q2 : q≠2 := by rintro rfl;have := dvd_pow_self 2 (show padicValNat 2 n≠0 by omega);omega
    have ord := block_order qp bq dd od (seed_squarefree D)
    obtain ⟨mem,dv,_⟩ := primitive_profile D dd hi qp q2 hit ord
    exact ⟨mem,hit,ord,dv⟩
  have lower := sub_one_lt_natAbs_cyclotomic_eval (n:=2*d) (q:=2) (by omega) (by decide)
  change 1<B at lower
  have ne : F.Nonempty := Nat.nonempty_primeFactors.mpr lower
  let Q := F.max' ne
  have qm : Q∈F := F.max'_mem _
  obtain ⟨qo,qb,order,_⟩ := prof Q qm
  refine ⟨Q,qo,qb,order,?_⟩
  have upper (q : ℕ) (m : q∈F) : q≤Q := le_max' _ _ m
  let K := (Q-1)/(6*d)
  let code (q : ℕ) := (q-1)/(6*d)
  have decode {q : ℕ} (m : q∈F) : q=6*d*code q+1 := by
    have eq := Nat.div_mul_cancel (prof q m).2.2.2
    rw [Nat.mul_comm] at eq
    change 6*d*code q=q-1 at eq
    have := (Nat.prime_of_mem_primeFactors m).two_le
    omega
  have count : F.card≤(Icc 1 K).card := by
    apply card_le_card_of_injOn code
    · intro q m
      apply mem_Icc.mpr
      constructor
      · by_contra! h
        have e := decode m
        rw [show code q=0 by omega,mul_zero] at e
        have := (Nat.prime_of_mem_primeFactors m).two_le
        omega
      · exact Nat.div_le_div_right (Nat.sub_le_sub_right (upper q m) 1)
    · intro q m r mr e
      exact (decode m).trans ((congrArg (fun k => 6*d*k+1) e).trans (decode mr).symm)
  have cnt : F.card≤K := by simpa using count
  have qp := (Nat.prime_of_mem_primeFactors qm).pos
  have bound : B≤(2:ℕ)^((Q.log2+1)*K) := by
    have logbound : Q < 2^(Q.log2+1) := (Nat.log2_lt qp.ne').mp (Nat.lt_succ_self _)
    calc B = ∏q∈F,q := (Nat.prod_primeFactors_of_squarefree sq).symm
         _ ≤ ∏_q∈F,2^(Q.log2+1) := prod_le_prod' fun q m => (upper q m).trans logbound.le
         _ = (2^(Q.log2+1))^F.card := by simp
         _ ≤ (2^(Q.log2+1))^K := Nat.pow_le_pow_right (by positivity) cnt
         _ = _ := (pow_mul ..).symm
  have weight := (binary_block_lower (od.of_dvd_nat dd) (by omega : 0<d)).trans (Nat.mul_le_mul_left 4 bound)
  change 2^d.totient≤2^2*2^((Q.log2+1)*K) at weight
  rw [←pow_add] at weight
  have exponent := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp weight
  have size := Nat.div_mul_le_self (Q-1) (6*d)
  change K*(6*d)≤Q-1 at size
  calc 6*d*(d.totient-2) ≤ (6*d)*((Q.log2+1)*K) := Nat.mul_le_mul_left _ (by omega)
       _ = (K*(6*d))*(Q.log2+1) := by ring
       _ ≤ _ := Nat.mul_le_mul_right _ size

end FiveNoFive
#print axioms FiveNoFive.binary_block_lower
#print axioms FiveNoFive.multiplicative_order_growth
