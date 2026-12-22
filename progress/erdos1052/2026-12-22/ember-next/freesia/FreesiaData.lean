import FreesiaResidue

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {S : Finset ℕ} {r : ℤ}

structure FreesiaData (d j v q : ℕ) (r : ℤ) : Prop where
  room : 65536≤j
  main : 2^(2*v+1)*d^2+1 ≡ d*q [MOD 2^j]
  odd : d%8=1
  legal : Ivy (d-1)
  off : q≠2^(2*v+1)+1
  val : (q:ℤ)=1+2*(2^v-r)^2
  sm : |r|≤180

theorem freesia_data (bad : PoppyBad e d) (lower : 2*bayWidth d<e)
    (near : e<2*bayWidth d+Nat.log 2 e)
    (res : (2:ℤ)^(e/2) ≡ r [ZMOD e]) (sm : |r|≤180) :
    ∃ v q, FreesiaData d (bayWidth d) v q r := by
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  let E := padicValNat 2 n
  let j := bayWidth d
  let u := E-2*j
  have big : 524599≤E := by
    by_contra! small
    exact (Nat.not_le.mpr fail) (jasmine_pointwise D free small)
  have lg := crocus_log_le big
  have odd : Odd E := Nat.odd_iff.mpr (by have : E%6=1 := D.residue;omega)
  obtain ⟨_,_,dv⟩ := (camellia_residue D free).resolve_left (Nat.not_le.mpr fail)
  have md : d ≡ 1 [MOD E] := ((Nat.modEq_iff_dvd' free.1.le).mpr
    ((dvd_mul_left E 120).trans dv)).symm
  obtain ⟨q,C,m,H,eight,ivy,ou,scale,cap⟩ := dill_data D free fail
  have ed : elmDistance E (2*j)=u := by unfold elmDistance u j E;omega
  rw [ed] at H ou scale
  rcases H with ⟨_,lo⟩|⟨_,f,x,ux,hi⟩
  · let v := u/2
    have hv : u=2*v+1 := by unfold v;omega
    have sq : u<Nat.log 2 E ∧ m≤Nat.log 2 E ∧ 65536≤j ∧ u<j := by
      unfold u j E at *
      omega
    have no := dill_ne lo.main lo.big lo.below lo.near eight
      (show 1≤u by omega) sq.2.2.2 (Or.inr ⟨rfl,rfl⟩)
    have bound := (Nat.pow_le_pow_right (by decide : 0<2) sq.2.1).trans
      (Nat.pow_log_le_self 2 (show E≠0 by omega))
    have val := freesia_eq big (by omega : 2*v+1<Nat.log 2 E) sm
      (freesia_residue lo hv odd md res) (cap.trans_le bound)
    exact ⟨v,q,sq.2.2.1,by rw [←hv];exact lo.main,eight,ivy,by rw [←hv];exact no,val,sm⟩
  have := hi.split
  have := hi.lt
  omega

theorem freesia_nonzero (H : FreesiaData d j v q r) : r≠0 := by
  intro zero
  have eq := H.val
  rw [zero,sub_zero,←pow_mul,←pow_succ',mul_comm v 2,add_comm] at eq
  exact H.off (by exact_mod_cast eq)

#print axioms freesia_data
#print axioms freesia_nonzero

end FiveSeedForest
