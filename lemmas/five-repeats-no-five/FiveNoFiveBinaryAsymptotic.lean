import FiveNoFiveExceptionalCounts
namespace FiveNoFive
open Finset FermatSquarefree

theorem prime_block_profile {n p : ℕ} {S : Finset ℕ} (D : Data n S)
    (pp : p.Prime) (pa : p∣padicValNat 2 n) (high : 3<p) :
    ∀q∈(block p).primeFactors,
      q∈ordinary n S ∧ q∣2^(padicValNat 2 n)+1 ∧ orderOf (2:ZMod q)=2*p ∧
      6*p∣q-1 ∧ (q%8=1 ∨ q%8=3) ∧ q%5≠0 ∧ q%5≠4 := by
  have res := D.residue
  have od : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  have seedDv : block p∣2^(padicValNat 2 n)+1 := (block_dvd pp.pos).trans (binary_lift D pa)
  have p0 := pp.two_le
  have hi := high
  have p6 := index_one_mod_six D pp pa
  intro q h
  obtain ⟨qp,div,_⟩ := Nat.mem_primeFactors.mp h
  have hit := div.trans seedDv
  have q2 : q≠2 := by rintro rfl;have := dvd_pow_self 2 (show padicValNat 2 n≠0 by omega);omega
  have ord := block_order qp div pa od (seed_squarefree D)
  have qn := to_n qp q2 (hit.trans (seed D))
  have ns := fun qs => repeated_avoids_seed D qs hit
  have pm := Nat.mem_primeFactors.mpr ⟨qp,qn,D.perfect.2.ne'⟩
  have oq : q∈ordinary n S := mem_filter.mpr ⟨pm,q2,ns⟩
  have pred := MultiRepeat.pred_multiple qp (show 0<2*p by omega) ord
  have q3 : q≠3 := by
    rintro rfl
    have := Nat.le_of_dvd (by decide : 0<3-1) pred
    omega
  have no3 : ¬3∣q := fun d => q3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp d).symm
  have r3 := D.simpleResidue q pm q2 (simple D qp q2 qn ns)
  have g := qp.two_le
  have d3 : 3∣q-1 := by omega
  have c3p : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three pp).mpr (by omega)
  have joint := ((by decide : Nat.Coprime 3 2).mul_right c3p).mul_dvd_of_dvd_of_dvd d3 pred
  have q5 : q%5≠0 := fun h => D.noFive ((Nat.dvd_of_mod_eq_zero h).trans qn)
  refine ⟨oq,hit,ord,by simpa only [←Nat.mul_assoc] using joint,
    binary_source_mod_eight qp q2 od (by simpa only [Nat.add_comm 1] using hit),q5,?_⟩
  exact fun h => D.noFive (ordinary_successor D qp q2 ns qn Nat.prime_five (by decide) (by omega))

theorem large_binary_of_slot_bound {n p Q t : ℕ} {S : Finset ℕ} (D : Data n S)
    (pp : p.Prime) (pa : p∣padicValNat 2 n) (high : 3<p) (pos : 0<Q)
    (range_bound : Q<6*p*t+1) (size : 3*Q^t<2^p+1) :
    ∃q∈ordinary n S, Q<q ∧ q∣2^(padicValNat 2 n)+1 ∧ orderOf (2:ZMod q)=2*p := by
  let B := block p
  have prof := prime_block_profile D pp pa high
  have seedDv := (block_dvd pp.pos).trans (binary_lift D pa)
  have sq := (seed_squarefree D).squarefree_of_dvd seedDv
  by_contra! no
  have upper (q : ℕ) (m : q∈B.primeFactors) : q≤Q := by
    obtain ⟨o,v,r,_⟩ := prof q m
    by_contra! h
    exact no q o h v r
  let k (q : ℕ) := (q-1)/(6*p)
  have recover {q : ℕ} (m : q∈B.primeFactors) : q=6*p*k q+1 := by
    have h := Nat.div_mul_cancel (prof q m).2.2.2.1
    rw [Nat.mul_comm] at h
    change 6*p*k q=q-1 at h
    have := (Nat.prime_of_mem_primeFactors m).two_le
    omega
  have count : B.primeFactors.card≤(Finset.range t).card := by
    apply card_le_card_of_injOn k
    · intro q m
      apply mem_range.mpr
      by_contra! late
      have low := Nat.mul_le_mul_left (6*p) late
      have eq := recover m
      have bound := upper q m
      omega
    · intro q m r mem eq
      exact (recover m).trans ((congrArg (fun i => 6*p*i+1) eq).trans (recover mem).symm)
  rw [card_range] at count
  have cap : B≤Q^t := by
    calc B = ∏q∈B.primeFactors,q := (Nat.prod_primeFactors_of_squarefree sq).symm
         _ ≤ ∏_q∈B.primeFactors,Q := Finset.prod_le_prod' (fun q m => upper q m)
         _ = Q^B.primeFactors.card := by simp
         _ ≤ Q^t := Nat.pow_le_pow_right pos count
  have form := prime_block_formula pp (by omega)
  change 3*B=2^p+1 at form
  exact (Nat.not_le_of_gt size) (form ▸ Nat.mul_le_mul_left 3 cap)

private theorem slot_power_bound (q j t p : ℕ) (h : q ≤ 2^j) (hi : 2+j*t≤p) :
    3*q^t < 2^p+1 := by
  have powers := Nat.pow_le_pow_left h t
  rw [←pow_mul] at powers
  have prod := Nat.mul_le_mul (by decide : 3≤2^2) powers
  rw [←pow_add] at prod
  have mono := Nat.pow_le_pow_right (by decide : 0<2) hi
  exact Nat.lt_succ_of_le (prod.trans mono)

theorem billion_binary_of_large_index {n p : ℕ} {S : Finset ℕ} (D : Data n S)
    (pp : p.Prime) (pa : p∣padicValNat 2 n) (hi : 71000≤p) :
    ∃q∈ordinary n S, billionThreshold<q ∧ q∣2^(padicValNat 2 n)+1 ∧ orderOf (2:ZMod q)=2*p := by
  apply large_binary_of_slot_bound (t:=2350) D pp pa (by omega) (by decide)
  · change 1000000000<6*p*2350+1
    omega
  · exact slot_power_bound billionThreshold 30 2350 p (by decide) (by omega)

end FiveNoFive
#print axioms FiveNoFive.large_binary_of_slot_bound
#print axioms FiveNoFive.billion_binary_of_large_index
