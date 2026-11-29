import FiveNoFiveOrderCover
namespace FiveNoFive
open Finset

theorem support_size_below_billion {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (dd : d∣padicValNat 2 n) (dp : 0<d) (cap : d≤166666666) :
    d.primeFactors.card≤3 ∧ ∀p∈d.primeFactors,7≤p := by
  let T := d.primeFactors.erase 7
  have kinds (p : ℕ) (m : p∈d.primeFactors) : p=7 ∨ 1777≤p := by
    by_cases ha : 1777≤p
    · exact Or.inr ha
    · rcases middle_prime_index D (Nat.prime_of_mem_primeFactors m)
        ((Nat.dvd_of_mem_primeFactors m).trans dd) (by omega) with e|e <;> omega
  have large (p : ℕ) (m : p∈T) : 1777≤p :=
    (kinds p (mem_of_mem_erase m)).resolve_left (mem_erase.mp m).1
  have prod : 1777^T.card≤∏p∈T,p := by simpa using Finset.prod_le_prod' large
  have dv := (Finset.prod_dvd_prod_of_subset T d.primeFactors (fun p => p) (erase_subset 7 _)).trans (Nat.prod_primeFactors_dvd d)
  have upper := Nat.le_of_dvd dp dv
  have small : T.card≤2 := by
    by_contra! h
    have lower := Nat.pow_le_pow_right (by decide : 0<1777) (show 3≤T.card by omega)
    omega
  constructor
  · by_cases seven : 7∈d.primeFactors
    · have h := card_erase_add_one seven
      change T.card+1=_ at h
      omega
    · simpa [T,seven] using (show T.card≤3 by omega)
  · intro p m
    rcases kinds p m with e|h <;> omega

theorem lower_layers_size {d : ℕ} (card : d.primeFactors.card≤3)
    (low : ∀p∈d.primeFactors,7≤p) :
    (∏p∈d.primeFactors,(2^(d/p)+1)) ≤ 2^(3*(d/7+1)) := by
  have each (p : ℕ) (m : p∈d.primeFactors) : 2^(d/p)+1≤(2:ℕ)^(d/7+1) := by
    have cut : d/p≤d/7 := Nat.div_le_div_left (low p m) (by decide : 0<7)
    have mono := Nat.pow_le_pow_right (by decide : 0<2) (show d/p≤d/7 from cut)
    have pos := Nat.two_pow_pos (d/7)
    rw [pow_succ]
    omega
  have h := prod_le_prod' each
  simp only [prod_const,←pow_mul] at h
  exact h.trans (Nat.pow_le_pow_right (by decide : 0<2) (by rw [Nat.mul_comm 3]; exact Nat.mul_le_mul_left _ card))

theorem primitive_profile {n d q : ℕ} {S : Finset ℕ} (D : Data n S)
    (dd : d∣padicValNat 2 n) (hi : 3<d) (qp : q.Prime) (q2 : q≠2)
    (hit : q∣2^(padicValNat 2 n)+1) (ord : orderOf (2:ZMod q)=2*d) :
    q∈ordinary n S ∧ 6*d∣q-1 ∧ FiveBinaryBillionGrid.admissible q=true := by
  have res := D.residue
  have od : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  have qn := to_n qp q2 (hit.trans (seed D))
  have ns := fun qs => repeated_avoids_seed D qs hit
  have pm := Nat.mem_primeFactors.mpr ⟨qp,qn,D.perfect.2.ne'⟩
  have oq : q∈ordinary n S := mem_filter.mpr ⟨pm,q2,ns⟩
  have pred := MultiRepeat.pred_multiple qp (show 0<2*d by omega) ord
  have q3 : q≠3 := by rintro rfl;have := Nat.le_of_dvd (by decide : 0<3-1) pred;omega
  have n3 : ¬3∣q := fun h => q3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp h).symm
  have r3 := D.simpleResidue q pm q2 (simple D qp q2 qn ns)
  have g := qp.two_le
  have d3 : 3∣q-1 := by omega
  have nd : ¬3∣d := fun h => (show ¬3∣padicValNat 2 n by omega) (h.trans dd)
  have co := Nat.prime_three.coprime_iff_not_dvd.mpr nd
  have joint := ((by decide : Nat.Coprime 3 2).mul_right co).mul_dvd_of_dvd_of_dvd d3 pred
  have n0 : q%5≠0 := fun h => D.noFive ((Nat.dvd_of_mod_eq_zero h).trans qn)
  have n4 : q%5≠4 := fun h => D.noFive (ordinary_successor D qp q2 ns qn Nat.prime_five (by decide) (by omega))
  have eight := binary_source_mod_eight qp q2 od (by simpa only [Nat.add_comm 1] using hit)
  refine ⟨oq,by simpa only [←Nat.mul_assoc] using joint,?_⟩
  rcases eight with a|a <;> simp [FiveBinaryBillionGrid.admissible,a,n0,n4]

end FiveNoFive
#print axioms FiveNoFive.lower_layers_size
#print axioms FiveNoFive.primitive_profile
