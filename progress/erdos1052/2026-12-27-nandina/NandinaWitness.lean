import MahoniaDensity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H K L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

attribute [local irreducible] mhnPrior_quillAll

theorem ndn_quot_bound (W : istPrior_XenonWitness e d j h u q k)
    (H : IstData e d j h v m w) (bad : e+15<4*h+Nat.log 2 e)
    (far : Nat.log 2 e+3≤u) : q<2^(u-8) := by
  have sp := W.lower.split
  have sp' := H.lower.split
  have vu : v=u := by omega
  subst v
  have same : w=q := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt W.lower.big)
    (H.lower.first.symm.trans W.lower.first)
  have scale := H.scale
  have limit : m≤u-8 := by omega
  rw [←same]
  exact H.upper.trans_le (Nat.pow_le_pow_right (by decide) limit)

theorem ndn_positive (W : istPrior_XenonWitness e d j h u q k)
    (small : q<2^(u-8)) : 0<k := by
  have far := W.far
  have qle := small.trans_le
    (Nat.pow_le_pow_right (by decide) (show u-8≤u-1 by omega))
  have vle := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show (u+3)/2≤u-1 by omega)
  have dbl : 2^u=2*2^(u-1) := by
    rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤u)]
  by_contra! z
  have ek : e*k=0 := by rw [show k=0 by omega,mul_zero]
  have vpos : 0<(2:ℕ)^((u+3)/2) := by positivity
  rcases W.eq with ⟨_,eq⟩|⟨_,eq⟩ <;> omega

theorem ndn_witness {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n)) :
    let e := padicValNat 2 n
    let u := e-2*bayWidth d
    ∃ q k, istPrior_XenonWitness e d (bayWidth d) (bayHeight d) u q k ∧
      0<k ∧ q<2^(u-8) ∧ d%8=1 ∧ u%2=1 := by
  obtain ⟨side,q,k,W⟩ := (istPrior_xenon_witness D free ep).resolve_left bad.not_ge
  have fail : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,bad⟩
  obtain ⟨v,m,w,H⟩ := ist_record fail side.le
  have far : Nat.log 2 (padicValNat 2 n)+3≤padicValNat 2 n-2*bayWidth d := by
    by_contra! close
    exact bad.not_ge (istPrior_jade_range D free ep (Or.inl (by omega)))
  have small := ndn_quot_bound W H bad far
  have res : padicValNat 2 n%6=1 := D.residue
  exact ⟨q,k,W,ndn_positive W small,small,H.eight,by omega⟩

theorem ndn_word (fail : PoppyBad e d) (W : istPrior_XenonWitness e d j h u q k)
    (eight : d%8=1) (pos : 1≤a) (le : a≤u) :
    let A := (d-1)%2^a
    A∈mhnPrior_quillAll a ∧ Odd (A+1) ∧
      (A+1)*q ≡ 1 [MOD 2^a] := by
  have dd := (Nat.mod_modEq (d-1) (2^a)).add_right 1
  rw [Nat.sub_add_cancel W.lower.big.le] at dd
  have dq : d*q ≡ 1 [MOD 2^u] := by
    rw [←W.lower.first]
    simpa only [zero_mul,zero_add] using
      (((dvd_refl (2^u)).modEq_zero_nat.mul_right ((2^j-d)^2)).add_right 1)
  have hit : (d-1)%2^a%2=(d-1)%2 := (Nat.mod_modEq _ _).of_dvd (pow_dvd_pow 2 pos)
  exact ⟨mhnPrior_quill_all_mem (mhnPrior_quinoa_path fail) a,Nat.odd_iff.mpr (by omega),
    (dd.mul_right q).trans (dq.of_dvd (pow_dvd_pow 2 le))⟩

theorem ndn_collapse (W : istPrior_XenonWitness e d j h u q k) (wide : 2*R≤u)
    (inv : B*q ≡ 1 [MOD 2^R]) :
    1+B*(e%2^R*k) ≡ 3*B [MOD 2^R] := by
  have b : 2^u ≡ 0 [MOD 2^R] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (by omega))
  have v : 2^((u+3)/2) ≡ 0 [MOD 2^R] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (by omega))
  have md : q+e%2^R*k ≡ 3 [MOD 2^R] := by
    apply (((Nat.mod_modEq e (2^R)).mul_right k).add_left q).trans
    rcases W.eq with ⟨_,eq⟩|⟨_,eq⟩
    · have aux := v.add_right (q+e*k)
      rw [zero_add,←add_assoc,eq] at aux
      exact aux.symm.trans (by simpa only [add_zero] using b.add_left 3)
    rw [eq]
    simpa only [add_zero] using (b.add_left 3).add v
  apply (inv.symm.add_right _).trans
  rw [←mul_add,mul_comm 3 B]
  exact md.mul_left B

#print axioms ndn_quot_bound
#print axioms ndn_positive
#print axioms ndn_witness
#print axioms ndn_word
#print axioms ndn_collapse

end FiveSeedForest
