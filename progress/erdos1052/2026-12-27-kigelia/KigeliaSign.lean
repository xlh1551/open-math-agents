import KigeliaLower
import KigeliaUpper

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem kgl_failure {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n)) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let u := elmDistance e (2*j)
    Odd p ∧ Odd u ∧ ∃ w : ℕ, 0<w ∧
      ((2*j≤e ∧ Odd w ∧ (30*w)^2≤2^(u-12) ∧ (p*w)%4096∈kglLow) ∨
       (2*j≤e ∧ Odd w ∧ (30*w)^2≤2^(3*u-100) ∧ (4096-(p*w)%4096)%4096∈kglLow) ∨
       (e<2*j ∧ (120*w)^2≤2^(u-12) ∧ (p*w)%1024∈kglHigh)) := by
  intro e j u
  have res : padicValNat 2 n%6=1 := D.residue
  have op := pp.odd_of_ne_two (by intro eq;rw [eq] at fac;omega)
  have ou : Odd u := by
    apply Nat.odd_iff.mpr
    unfold u j e elmDistance
    omega
  refine ⟨op,ou,?_⟩
  unfold u j e
  rcases lt_or_ge (padicValNat 2 n) (2*bayWidth d) with upper|lower
  · obtain ⟨m,t,f,x,q,H⟩ := endive_data D free bad upper
    obtain ⟨_,_,dv⟩ := (camellia_residue D free).resolve_left bad.not_ge
    have lo : 27≤elmDistance (padicValNat 2 n) (2*bayWidth d) := by
      have := ist_square_failure D free pp fac bad
      unfold elmDistance
      omega
    obtain ⟨w,pos,power,hit⟩ := kgl_upper H pp op fac dv lo (hls_distance D free bad upper) bad
    exact ⟨w,pos,Or.inr (Or.inr ⟨upper,power,hit⟩)⟩
  have fail : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,bad⟩
  obtain ⟨v,m,q,H⟩ := ist_record fail lower
  have sp := H.lower.split
  have eq : v=elmDistance (padicValNat 2 n) (2*bayWidth d) := by unfold elmDistance;omega
  rw [eq] at H
  obtain ⟨w,pos,odd,hit⟩ := kgl_lower fail pp fac H
  refine ⟨w,pos,?_⟩
  rcases hit with h|h
  · exact Or.inl ⟨lower,odd,h⟩
  exact Or.inr (Or.inl ⟨lower,odd,h⟩)

#print axioms kgl_failure

end FiveSeedForest
