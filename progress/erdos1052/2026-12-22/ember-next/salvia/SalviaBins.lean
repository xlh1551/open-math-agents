import RedbudExample

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {f : ℕ → ℕ} {ξ : ℤ} {J : ℕ}

theorem salvia_bins (np : 0<N) (X : ℕ) :
    ∃i j : ℕ, i<j ∧ j≤8192 ∧ 8192*((i*X)%N)/N=8192*((j*X)%N)/N := by
  let F (i : ℕ) := 8192*((i*X)%N)/N
  have maps : Set.MapsTo F (range 8193) (range 8192) := by
    intro i _
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul np).mpr
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ np) (by decide)
  obtain ⟨i,hi,j,hj,ne,eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp : (range 8192).card < (range 8193).card) maps
  have il := mem_range.mp hi
  have jl := mem_range.mp hj
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact ⟨i,j,lt,by omega,eq⟩
  exact ⟨j,i,lt,by omega,eq.symm⟩

theorem salvia_short (np : 0<N) (period : ∀k : ℕ,0<k → k≤8192 → ¬N∣k*x) :
    ∃k y : ℕ,k≤8192 ∧ 0<y ∧ 8192*y<N ∧
      (k*x ≡ y [MOD N] ∨ k*x+y ≡ 0 [MOD N]) := by
  obtain ⟨i,j,lt,cap,eq⟩ := salvia_bins np x
  let a := (i*x)%N
  let b := (j*x)%N
  change 8192*a/N=8192*b/N at eq
  have aa := Nat.mod_add_div (8192*a) N
  have bb := Nat.mod_add_div (8192*b) N
  rw [eq] at aa
  have ra := Nat.mod_lt (8192*a) np
  have rb := Nat.mod_lt (8192*b) np
  have hit : a+(j-i)*x ≡ b [MOD N] := by
    calc
      _ ≡ i*x+(j-i)*x [MOD N] := (Nat.mod_modEq _ _).add_right _
      _ = j*x := by rw [←add_mul,Nat.add_sub_of_le lt.le]
      _ ≡ b [MOD N] := (Nat.mod_modEq _ _).symm
  have ne : a≠b := by
    intro ab
    rw [←ab] at hit
    exact period (j-i) (by omega) (by omega) (Nat.add_modEq_left_iff.mp hit)
  rcases lt_or_gt_of_ne ne with ab|ab
  · refine ⟨j-i,b-a,by omega,by omega,by omega,Or.inl ?_⟩
    apply Nat.ModEq.add_left_cancel' a
    rwa [Nat.add_sub_of_le ab.le]
  refine ⟨j-i,a-b,by omega,by omega,by omega,Or.inr ?_⟩
  apply Nat.ModEq.add_left_cancel' b
  rwa [add_zero,add_comm ((j-i)*x),←add_assoc,Nat.add_sub_of_le ab.le]

#print axioms salvia_bins
#print axioms salvia_short

end FiveSeedForest
