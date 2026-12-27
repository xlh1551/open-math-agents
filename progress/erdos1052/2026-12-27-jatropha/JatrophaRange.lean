import JatrophaPrefix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem jtr_three_bound (bad : PoppyBad e d) (pp : p.Prime) (fac : e=p^2)
    (res : p%4=3) (side : 2*bayWidth d≤e) :
    let s := Nat.log 2 e
    let u := e-2*bayWidth d
    let g := e+4-4*bayHeight d
    (s+10≤2*u ∧ 37≤u) ∨
    (s+13≤u+g ∧ 25≤u ∧ (u+g=s+13 → bayHeight d%60=1)) := by
  intro s u g
  obtain ⟨v,m,q,H⟩ := ist_record bad side
  have sp := H.lower.split
  have sc := H.scale
  have gap := H.gap
  obtain ⟨_,_,_,_,cap,_⟩ := jtr_facts bad pp fac H
  unfold u s g
  rcases jtr_three bad pp fac H res with neg|⟨lo,big,_⟩
  · left;omega
  exact Or.inr ⟨by omega,by omega,fun _ => jtr_saturated_three bad H fac big (by omega)⟩

theorem jtr_one_bound (bad : PoppyBad e d) (pp : p.Prime) (fac : e=p^2)
    (res : p%4=1) (side : 2*bayWidth d≤e) :
    let s := Nat.log 2 e
    let u := e-2*bayWidth d
    let g := e+4-4*bayHeight d
    (s+13≤2*u ∧ 39≤u) ∨
    (s+10≤u+g ∧ 23≤u ∧ (u+g=s+10 → bayHeight d%60=1 ∨ bayHeight d%60=13)) := by
  intro s u g
  obtain ⟨v,m,q,H⟩ := ist_record bad side
  have sp := H.lower.split
  have sc := H.scale
  have gap := H.gap
  obtain ⟨_,_,_,far,_⟩ := jtr_facts bad pp fac H
  unfold u s g
  rcases jtr_one bad pp fac H res with neg|⟨lo,big,_⟩
  · left;omega
  exact Or.inr ⟨by omega,by omega,fun _ => jtr_saturated_one bad H fac big (by omega)⟩

theorem jtr_twenty_three (bad : PoppyBad e d) (pp : p.Prime) (fac : e=p^2)
    (H : IstData e d (bayWidth d) (bayHeight d) 23 m q) :
    let g := e+4-4*bayHeight d
    let s := Nat.log 2 e
    p%4=1 ∧ 2^23+3+30*p=2^13+q ∧
    (s=g+12 ∨ (s=g+13 ∧ (bayHeight d%60=1 ∨ bayHeight d%60=13))) := by
  intro g s
  obtain ⟨odd,_,_,_,cap,_⟩ := jtr_facts bad pp fac H
  have op := Nat.odd_iff.mp odd
  have gap := H.gap
  have sc := H.scale
  have res : p%4=1 := by
    by_contra no
    rcases jtr_three bad pp fac H (by omega) with neg|⟨lo,_⟩ <;> omega
  rcases jtr_one bad pp fac H res with neg|⟨lo,big,eq⟩
  · omega
  refine ⟨res,eq (by omega),?_⟩
  unfold g s
  by_cases tight : 2*m=Nat.log 2 e+10
  · exact Or.inr ⟨by omega,jtr_saturated_one bad H fac big tight⟩
  exact Or.inl (by omega)

theorem jtr_twenty_five (bad : PoppyBad e d) (pp : p.Prime) (fac : e=p^2)
    (H : IstData e d (bayWidth d) (bayHeight d) u m q) (res : p%4=3) (near : u≤26) :
    let g := e+4-4*bayHeight d
    let s := Nat.log 2 e
    u=25 ∧ 2^u+3+90*p=2^((u+3)/2)+q ∧ s=g+12 ∧ bayHeight d%60=1 ∧
    (g%120=1 ∨ g%120=49) ∧ (s%120=13 ∨ s%120=61) ∧ 121≤g ∧ 2^133≤e := by
  intro g s
  obtain ⟨_,ee,e5,_,cap,base,_⟩ := jtr_facts bad pp fac H
  have odd := H.odd
  have sc := H.scale
  have er := H.res
  rcases jtr_three bad pp fac H res with neg|⟨lo,big,eq⟩
  · omega
  have ex : u=25 := by omega
  have tight : 2*m=Nat.log 2 e+13 := by omega
  have hh := jtr_saturated_three bad H fac big tight
  have sg : s=g+12 := by unfold s g;omega
  have hit : g%120=1 ∨ g%120=49 := by unfold g;omega
  have log : 133≤Nat.log 2 e := by unfold s at sg;omega
  refine ⟨ex,eq (by omega),sg,hh,hit,by omega,by unfold s at sg;omega,?_⟩
  exact (Nat.pow_le_pow_right (by decide : 0<2) log).trans
    (Nat.pow_log_le_self 2 (by omega))

theorem jtr_three_failure {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2) (res : p%4=3)
    (fail : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n)) :
    let e := padicValNat 2 n
    let s := Nat.log 2 e
    let j := bayWidth d
    let h := bayHeight d
    2*j+27≤e ∨ (2^133≤e ∧ (e+27≤2*j ∨
      (e=2*j+25 ∧ s=(e+4-4*h)+12 ∧ h%60=1 ∧ (s%120=13 ∨ s%120=61)))) := by
  intro e s j h
  have bad : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,fail⟩
  unfold s e j h
  rcases lt_or_ge (padicValNat 2 n) (2*bayWidth d) with up|side
  · have old := ist_square_failure D free pp fac fail
    exact Or.inr ⟨by omega,Or.inl (by omega)⟩
  obtain ⟨u,m,q,H⟩ := ist_record bad side
  have sp := H.lower.split
  by_cases far : 27≤u
  · exact Or.inl (by omega)
  obtain ⟨ex,_,sg,hh,_,phase,_,large⟩ := jtr_twenty_five bad pp fac H res (by omega)
  exact Or.inr ⟨large,Or.inr ⟨by omega,sg,hh,phase⟩⟩

theorem jtr_three_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2) (res : p%4=3)
    (near : padicValNat 2 n≤2*bayWidth d+26) (small : padicValNat 2 n<2^133) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! fail
  have := jtr_three_failure D free pp fac res fail
  omega

theorem jtr_three_window {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2) (res : p%4=3)
    (near : padicValNat 2 n≤2*bayWidth d+26) (upper : 2*bayWidth d≤padicValNat 2 n+26)
    (phase : Nat.log 2 (padicValNat 2 n)%120≠13 ∧ Nat.log 2 (padicValNat 2 n)%120≠61) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! fail
  have := jtr_three_failure D free pp fac res fail
  omega

#print axioms jtr_three_bound
#print axioms jtr_one_bound
#print axioms jtr_twenty_three
#print axioms jtr_twenty_five
#print axioms jtr_three_failure
#print axioms jtr_three_height
#print axioms jtr_three_window

end FiveSeedForest
