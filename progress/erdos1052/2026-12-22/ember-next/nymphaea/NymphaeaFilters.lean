import MonardaRun

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def nymHigh (l k p : ℕ) : Bool :=
  [7,11,13,31,41].all fun r => !(p%r == 2^(l+k)%r)

def nymSquare (l t k n r : ℕ) : Bool :=
  (List.range r).any fun z =>
    (z^2+2^(k+1-t+2))%r == ((n+1)^2+2^(k+2*l)*(n+1))%r

def nymEnd (l w t k n : ℕ) : Bool :=
  decide (27≤k+t-1) && ((k+t-1)%4 == w) && (n%8 == 0) &&
    nymSquare l t k n 7 && nymSquare l t k n 31

theorem nym_reduce (cycle : 2^60 ≡ 1 [MOD r]) (hl : l=h%60) :
    2^h ≡ 2^l [MOD r] := by
  have hit := cycle.pow (h/60)
  rw [←pow_mul,one_pow] at hit
  have out := hit.mul_right (2^(h%60))
  rwa [←pow_add,Nat.div_add_mod,one_mul,←hl] at out

theorem nym_data (bad : PoppyBad e d) (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) :
    41<2^bayHeight d-1 ∧ m≤bayWidth d-bayHeight d ∧ bayHeight d%4=1 := by
  have sc := H.scale
  have grade := H.grade
  have lt := H.main.lt
  have sp := H.main.split
  have ux := H.ux
  have eq : 2*m+4*bayHeight d=e+elmDistance e (2*bayWidth d)+4 := by
    unfold elmDistance
    omega
  obtain ⟨_,height,width,_⟩ := waterlily_room bad eq
  have bound := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 6≤bayHeight d)
  refine ⟨by omega,by omega,?_⟩
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  exact jasmine_height D free fail

theorem nym_high (bad : PoppyBad e d) (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (hl : l=bayHeight d%60) (km : k≤m) :
    nymHigh l k (jsnTop d (bayWidth d) (bayHeight d) k)=true := by
  obtain ⟨height,width,_⟩ := nym_data bad H
  have hj := H.main.hc
  have eq := H.band.sum
  generalize hx : 2^bayWidth d-d=D at eq
  rw [show bayWidth d=bayHeight d+k+(bayWidth d-bayHeight d-k) by omega,pow_add] at eq
  have fl := endive_floor H.band.pos eq (by positivity)
  unfold jsnTop
  rw [hx,nymHigh,List.all_eq_true]
  intro r rr
  have test : r.Prime ∧ r≠2 ∧ r≤41 ∧ 2^60 ≡ 1 [MOD r] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rr
    rcases rr with rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨pr,odd,small,cycle⟩ := test
  simp only [Bool.not_eq_true',beq_eq_false_iff_ne]
  intro hit
  have aux : D/2^(bayWidth d-bayHeight d-k) ≡ 2^(bayHeight d+k) [MOD r] := by
    have md := (nym_reduce cycle hl).mul_right (2^k)
    rw [←pow_add,←pow_add] at md
    exact (show _ ≡ 2^(l+k) [MOD r] from hit).trans md.symm
  rw [←fl,show ∀ x y : ℕ, x+(y+1)=(x+1)+y by intros;omega] at aux
  exact saffron_avoid bad pr odd (by omega) _ (Nat.add_modEq_right_iff.mp aux.symm)

theorem nym_identity (H : EndiveRecord e d j h u g m t f x q) :
    (2*(2^j-d)+q)^2+2^(u+2)=q^2+2^(m+2*h)*q := by
  have sc := H.scale
  have grade := H.grade
  have lt := H.main.lt
  have sp := H.main.split
  have ux := H.ux
  have main := H.main.first
  rw [←ux] at main
  rw [show m+2*h=j+2 by omega,pow_add 2 j,pow_add 2 u]
  nlinarith only [main,congrArg (· *q) H.band.sum]

theorem nym_square (H : EndiveRecord e d j h u g m t f x q) (hl : l=h%60)
    (cycle : 2^60 ≡ 1 [MOD r]) (rp : 0<r) :
    nymSquare l t m (q-1) r=true := by
  let z := 2*(2^j-d)+q
  have off := H.offset
  have qp : 0<q := by have := H.main.oq;omega
  have eq := nym_identity H
  rw [nymSquare,List.any_eq_true]
  refine ⟨z%r,List.mem_range.mpr (Nat.mod_lt _ rp),?_⟩
  rw [beq_iff_eq,Nat.sub_add_cancel qp,show m+1-t=u by omega]
  change (z%r)^2+2^(u+2) ≡ q^2+2^(m+2*l)*q [MOD r]
  refine (((Nat.mod_modEq z r).pow 2).add_right _).trans ?_
  unfold z
  rw [eq]
  have md := ((nym_reduce cycle hl).pow 2).mul_left (2^m)
  rw [←pow_mul,←pow_mul,mul_comm h 2,mul_comm l 2,←pow_add,←pow_add] at md
  exact (md.mul_right q).add_left _

theorem nym_end (H : EndiveRecord e d j h u g m t f x q) (hl : l=h%60)
    (em : w=e%4) (small : t≤9) :
    nymEnd l w t m (jsnBottom q m m)=true := by
  have off := H.offset
  have sc := H.scale
  have grade := H.grade
  have gap := H.gap
  have ux := H.ux
  have ex := H.main.ex
  have eight := H.eight
  have dv : 8∣2^(j-x)*f := dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 3≤j-x)) _
  have dj : 8∣2^j := pow_dvd_pow 2 (by omega : 3≤j)
  have a : 27≤m+t-1 := by omega
  have b : (m+t-1)%4=w := by omega
  have c : (q-1)%8=0 := by omega
  simp only [nymEnd,jsnBottom,Nat.sub_self,pow_zero,Nat.div_one,Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq]
  exact ⟨⟨⟨⟨a,b⟩,c⟩,nym_square H hl (by decide) (by decide)⟩,
    nym_square H hl (by decide) (by decide)⟩

#print axioms nym_reduce
#print axioms nym_data
#print axioms nym_high
#print axioms nym_identity
#print axioms nym_square
#print axioms nym_end

end FiveSeedForest
