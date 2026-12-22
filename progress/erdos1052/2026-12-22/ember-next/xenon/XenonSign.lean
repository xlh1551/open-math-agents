import XenonFifteen

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem xenon_sign (H : PeonyLower e d j h u q) (ep : e.Prime) (odd : Odd e)
    (large : 65536≤e) (cap : 2*q≤2^u) (old : e≤4*2^u+q+4)
    (dv : 120*e∣d-1) (oh : Odd h) (gp : 3≤e+4-4*h) (res : (e+4-4*h)%3≠2) :
    ∃ k, XenonEq e u q k ∧ 16*(e*k)≤17*2^u ∧ (e+1≠4*h → e*k<2^u) := by
  have ho := Nat.odd_iff.mp oh
  rcases jade_sign ep odd with ⟨c,s⟩|⟨c,s⟩
  · obtain ⟨k,eq,bound,_⟩ := jade_plus H ep odd large cap old dv c s
    exact ⟨k,Or.inl ⟨c,eq⟩,by omega,fun _ => bound⟩
  obtain ⟨k,eq,bound,gain,_⟩ := jade_minus H ep odd large cap old dv c s
  exact ⟨k,Or.inr ⟨c,eq⟩,bound,fun ne => gain (by omega)⟩

theorem xenon_exact (H : PeonyLower e d j h u q) (ep : e.Prime) (r : e%6=1)
    (large : 65536≤e) (cap : 2*q≤2^u) (old : e≤4*2^u+q+4)
    (dv : 120*e∣d-1) (eq : XenonEq e u q k) : k%120=xenonK e u := by
  obtain ⟨lo,_,eight,veight,_⟩ := jade_scale large cap old
  obtain ⟨_,dm15,d8⟩ := jade_small_mod dv (by have := H.big;omega)
  have q8 := fern_eight d8 H.first (by omega)
  have five : ¬5∣e := by
    intro hit
    have := (Nat.dvd_prime ep).mp hit
    omega
  refine xenon_crt r five ?_ (xenon_fifteen H (Nat.odd_iff.mpr (by omega)) dm15 eq)
  rcases eq with ⟨_,eq⟩|⟨_,eq⟩ <;> omega

#print axioms xenon_sign
#print axioms xenon_exact

end FiveSeedForest
