import ElderResidue

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {S : Finset ℕ}

structure ElderData (e d j u t q : ℕ) : Prop where
  time : 2*t=u+1
  positive : 0<u
  below : u+16≤Nat.log 2 e
  room : 65536≤j
  wide : 8*u+64≤j
  main : d^2+2^u ≡ d*q [MOD 2^j]
  odd : d%8=1
  legal : Ivy (d-1)
  small : q<e
  off : q≠1+2^u
  residue : ∀ r : ℤ, (2:ℤ)^(e/2) ≡ r [ZMOD e] →
    (q:ℤ) ≡ 2^u+(1-2^t*r)^2 [ZMOD e]

theorem elder_data (bad : PoppyBad e d) (upper : e<2*bayWidth d) :
    let j := bayWidth d
    let u := 2*j-e
    ∃ q, ElderData e d j u ((u+1)/2) q := by
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  let E := padicValNat 2 n
  intro j u
  have big : 524599≤E := by
    by_contra! small
    exact (Nat.not_le.mpr fail) (jasmine_pointwise D free small)
  have lg := crocus_log_le big
  have odd : Odd E := Nat.odd_iff.mpr (by have : E%6=1 := D.residue;omega)
  obtain ⟨_,_,dv⟩ := (camellia_residue D free).resolve_left (Nat.not_le.mpr fail)
  have md : d ≡ 1 [MOD E] := ((Nat.modEq_iff_dvd' free.1.le).mpr
    ((dvd_mul_left E 120).trans dv)).symm
  obtain ⟨q,C,m,H,eight,ivy,ou,scale,sm⟩ := dill_data D free fail
  have ed : elmDistance E (2*j)=u := by unfold elmDistance u j E;omega
  rw [ed] at H ou scale
  rcases H with ⟨_,lo⟩|⟨_,f,x,ux,hi⟩
  · have := lo.split;omega
  have h := (endive_width D free fail upper).1
  have sq : u+16≤Nat.log 2 E ∧ m≤Nat.log 2 E := by
    unfold u j E at *
    omega
  have time : 2*((u+1)/2)=u+1 := by omega
  have room : 65536≤j ∧ 8*u+64≤j := by
    unfold u j E at *
    omega
  have main := hi.main
  rw [←ux] at main
  have no := dill_ne (A := 1) (C := 2^u) (by simpa only [one_mul] using main)
    hi.big hi.below hi.near eight (by omega : 1≤u) (by omega) (Or.inl ⟨rfl,rfl⟩)
  have bound := (Nat.pow_le_pow_right (by decide : 0<2) sq.2).trans
    (Nat.pow_log_le_self 2 (show E≠0 by omega))
  exact ⟨q,time,by omega,sq.1,room.1,room.2,main,eight,ivy,sm.trans_le bound,no,
    fun _ res => elder_residue hi ux time odd md res⟩

#print axioms elder_data

end FiveSeedForest
