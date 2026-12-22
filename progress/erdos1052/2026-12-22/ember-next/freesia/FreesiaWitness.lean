import FreesiaMultiple

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {r : ℤ}

structure FreesiaWitness (e d j h u v m q : ℕ) (r : ℤ) : Prop where
  large : 524599≤e
  odd : e%2=1
  lower : PeonyLower e d j h u q
  time : u=2*v+1
  gap : Nat.log 2 e≤u
  cap : 2*m+12≤u+Nat.log 2 e
  upper : q<2^m
  val : (q:ℤ) ≡ 1+2*(2^v-r)^2 [ZMOD e]
  ne : (q:ℤ)≠1+2*(2^v-r)^2
  eight : q%8=1
  ds : d%8=1
  legal : Ivy (d-1)
  sm : |r|≤180

theorem freesia_witness (bad : PoppyBad e d) (res : (2:ℤ)^(e/2) ≡ r [ZMOD e])
    (sm : |r|≤180) :
    ∃ v m q, FreesiaWitness e d (bayWidth d) (bayHeight d) (e-2*bayWidth d) v m q r := by
  have gap := freesia_gap bad res sm
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  let E := padicValNat 2 n
  let j := bayWidth d
  let u := E-2*j
  have big : 524599≤E := by
    by_contra! small
    exact (Nat.not_le.mpr fail) (jasmine_pointwise D free small)
  have log : 19≤Nat.log 2 E := Nat.le_log_of_pow_le (by decide) (by omega)
  have odd : Odd E := Nat.odd_iff.mpr (by have : E%6=1 := D.residue;omega)
  obtain ⟨_,_,dv⟩ := (camellia_residue D free).resolve_left (Nat.not_le.mpr fail)
  have md : d ≡ 1 [MOD E] := ((Nat.modEq_iff_dvd' free.1.le).mpr
    ((dvd_mul_left E 120).trans dv)).symm
  obtain ⟨q,C,m,H,eight,ivy,ou,scale,cap⟩ := dill_data D free fail
  obtain ⟨_,width,_⟩ := (gardenia_data D free).resolve_left (Nat.not_le.mpr fail)
  have ed : elmDistance E (2*j)=u := by unfold elmDistance u j E;omega
  rw [ed] at H ou scale width
  rcases H with ⟨_,lo⟩|⟨_,f,x,ux,hi⟩
  · let v := u/2
    have hv : u=2*v+1 := by unfold v;omega
    have sq : Nat.log 2 E≤u ∧ 2*m+12≤u+Nat.log 2 E ∧ 65536≤j ∧ u<j := by
      unfold u j E at *
      omega
    have no := dill_ne lo.main lo.big lo.below lo.near eight
      (show 1≤u by omega) sq.2.2.2 (Or.inr ⟨rfl,rfl⟩)
    have ne : (q:ℤ)≠1+2*(2^v-r)^2 := by
      intro eq
      apply freesia_false (d := d) (j := j) (v := v) (q := q) (r := r)
      exact ⟨sq.2.2.1,by rw [←hv];exact lo.main,eight,ivy,by rw [←hv];exact no,eq,sm⟩
    exact ⟨v,m,q,big,Nat.odd_iff.mp odd,lo,hv,sq.1,sq.2.1,cap,freesia_residue lo hv odd md res,
      ne,fern_eight eight lo.first (by omega),eight,ivy,sm⟩
  have := hi.split
  have := hi.lt
  omega

#print axioms freesia_witness

end FiveSeedForest
