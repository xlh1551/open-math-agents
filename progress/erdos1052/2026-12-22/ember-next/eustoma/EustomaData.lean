import DogwoodPrime

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure EustData (e d f x j h u t m q : ℕ) : Prop where
  high : NettleUpper e d f x j h q
  legal : Ivy (d-1)
  hu : u=j-x
  time : 2*t=u+1
  oh : h%2=1
  scale : m+2*h=j+2
  deep : m+(j-h+2)+2 ≤ 2*(h-2+u)
  term : u ≤ m+(j-h+2)
  wide : 2*u+2 ≤ j
  top : q<2^m
  bot : 2^m<4*q

theorem eust_data {R : ℤ} (bad : PoppyBad e d) (upper : e<2*bayWidth d)
    (res : (2:ℤ)^(e/2) ≡ R [ZMOD e]) :
    let j := bayWidth d
    let u := 2*j-e
    let t := (u+1)/2
    ∃ f x m q, EustData e d f x j (bayHeight d) u t m q ∧
      ((e:ℤ) ≤ 2^u+(1-2^t*R)^2 ∨ (q:ℤ) = 2^u+(1-2^t*R)^2) := by
  obtain ⟨_,_,big,width,low,_⟩ := quill_facts bad
  have grow := (nerine_growth (show 361≤e by omega)).2
  unfold elmDistance at width
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  let E := padicValNat 2 n
  intro j u t
  have oe : E%6=1 := D.residue
  have odd : Odd E := Nat.odd_iff.mpr (by omega)
  have oh := Nat.odd_iff.mp (camellia_leaf D free).2.2
  obtain ⟨_,_,dv⟩ := (camellia_residue D free).resolve_left fail.not_ge
  have de : d ≡ 1 [MOD E] := ((Nat.modEq_iff_dvd' free.1.le).mpr
    ((dvd_mul_left E 120).trans dv)).symm
  obtain ⟨q,C,m,H,_,legal,_,scale,cap⟩ := dill_data D free fail
  have ed : elmDistance E (2*bayWidth d)=u := by unfold elmDistance u j E;omega
  rw [ed] at H scale
  rcases H with ⟨_,lo⟩|⟨_,f,x,ux,hi⟩
  · have := lo.split;omega
  have sp := hi.split
  have hu : 2*t=u+1 := by dsimp only [t,u,j,E] at *;omega
  have grade := (endive_width D free fail upper).1
  have val := elder_lower hi ux (by omega : E+4-4*bayHeight d+4*bayHeight d=E+4)
  rw [←pow_add,add_comm _ u,←scale,show 2*m=m*2 by omega,pow_mul] at val
  have bot : 2^m<4*q := by
    apply (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ)≠0)).mp
    rw [mul_pow (4:ℕ)]
    exact val
  have small : q < E := cap.trans_le
    ((Nat.pow_le_pow_right (by decide) (show m ≤ Nat.log 2 E by dsimp only [u,j,E] at *;omega)).trans
      (Nat.pow_log_le_self 2 (by omega)))
  refine ⟨f,x,m,q,⟨hi,legal,ux,hu,oh,?_,?_,?_,?_,cap,bot⟩,?_⟩
  all_goals try (dsimp only [u,j,E] at *;omega)
  exact or_iff_not_imp_left.mpr (fun h => elder_eq (elder_residue hi ux hu odd de res)
    small (lt_of_not_ge h))

#print axioms eust_data

end FiveSeedForest
