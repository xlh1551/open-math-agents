import IsatisData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def istRep (u : ℕ) : ℕ :=
  if u=1 then 1 else if u%4=3 then 3 else 5

def istPhase (k v : ℕ) : ℕ :=
  (2^v*(2^((k+9-v)%4+3)+119)^2+1)%120

def istResidue (m u : ℕ) : ℕ := istPhase (m%4) (istRep u)

theorem ist_cycle (a3 : 3≤a) (b3 : 3≤b) (same : a%4=b%4) :
    2^a ≡ 2^b [MOD 120] := by
  have c : 2^a%15=2^b%15 := by rw [nerine_cycle a,nerine_cycle b,same]
  have A : 8∣2^a := pow_dvd_pow 2 a3
  have B : 8∣2^b := pow_dvd_pow 2 b3
  unfold Nat.ModEq
  omega

theorem ist_represent (odd : u%2=1) :
    istRep u≤5 ∧ istRep u%4=u%4 ∧ 2^u ≡ 2^(istRep u) [MOD 120] := by
  unfold istRep
  split_ifs with eq h
  · subst u
    decide
  · exact ⟨by decide,by omega,ist_cycle (by omega) (by decide) (by omega)⟩
  exact ⟨by decide,by omega,ist_cycle (by omega) (by decide) (by omega)⟩

theorem ist_phase (H : IstData e d j h u m q) : q%120=istResidue m u := by
  obtain ⟨cap,same,rep⟩ := ist_represent H.odd
  have sz := H.room
  have ht := H.phase
  have sc := H.scale
  have sp := H.lower.split
  have phase : 2^j ≡ 2^((m%4+9-istRep u)%4+3) [MOD 120] :=
    ist_cycle (by omega) (by omega) (by omega)
  have dm : d ≡ 1 [MOD 120] := by
    have := H.eight
    have := H.lower.big
    have := nerine_fifteen H.band.legal
    unfold Nat.ModEq
    omega
  have diff : 2^j-d ≡ 2^((m%4+9-istRep u)%4+3)+119 [MOD 120] := by
    have := H.lower.below
    unfold Nat.ModEq at phase dm ⊢
    omega
  have goal := (rep.mul (diff.pow 2)).add_right 1
  rw [H.lower.first] at goal
  have out := (dm.mul_right q).symm.trans goal
  rw [one_mul] at out
  exact out

theorem ist_q_odd (H : IstData e d j h u m q) : q%2=1 := by
  have dm : d%2=1 := by have := H.eight;omega
  have ev : 2∣2^u*(2^j-d)^2 :=
    dvd_mul_of_dvd_left (dvd_pow_self 2 (by have := H.odd;omega : u≠0)) _
  have eq := congrArg (· % 2) H.lower.first
  rw [Nat.mul_mod d q,dm,one_mul,Nat.mod_mod] at eq
  omega

theorem ist_choose (H : IstData e d j h u m q) (hl : l=h%60) :
    ∃ i ∈ List.range ((2*m+2)/6), (4*l+2*m+1)%6+6*i=u := by
  have := H.scale
  have := H.res
  have := H.gap
  exact ⟨u/6,List.mem_range.mpr (by omega),by omega⟩

#print axioms ist_cycle
#print axioms ist_represent
#print axioms ist_phase
#print axioms ist_q_odd
#print axioms ist_choose

end FiveSeedForest
