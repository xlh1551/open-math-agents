import ChiveTree

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 48000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

-- g tracks 7 ∈ O, a the 11 exception, b the 17 exception.
-- x and y give the small powers at 11 and 17, or zero for omission.
def chiX (a : Bool) : List ℕ :=
  if a then [0,11^2,11^6,11^10,11^14] else [0]

def chiY (b : Bool) : List ℕ :=
  if b then [0,17^4,17^12] else [0]

def chiEntries (g a b : Bool) (x y : ℕ) : List (ℕ × ℕ × ℕ) :=
  (if g then [(7,7,3)] else []) ++
  (if a then [(31,31,5),(61,61,1)] else []) ++
  (if b then [(157,157,1),(41761,41761,1)] else []) ++
  (if x = 0 then [] else [(11,x,1)]) ++
  (if y = 0 then [] else [(17,y,1)])

def chiOff (a b : Bool) : ℕ :=
  (if a then 2 else 0) + (if b then 2 else 0)

def chiLast (g b : Bool) : ℕ := if g && !b then 7 else 30

def chiTest (t M m : ℕ) (g a b : Bool) (x y : ℕ) : Prop :=
  let L := chiEntries g a b x y
  let v := (L.map fun z => z.2.2).sum
  let A := M * (L.map fun z => z.2.1 + 1).prod
  let B := 2^m * (L.map fun z => z.2.1).prod
  v+10 ≤ m+chiOff a b →
    chiTree t 12 (L.map Prod.fst) (chiLast g b) A B (m-v+chiOff a b) = true

instance chiTestDec (t M m : ℕ) (g a b : Bool) (x y : ℕ) :
    Decidable (chiTest t M m g a b x y) := by
  unfold chiTest
  dsimp only
  infer_instance

theorem chi_check41_000 : ∀ P ∈ chvTable 41 false false,
    ∀ x ∈ chiX false, ∀ y ∈ chiY false, chiTest 41 P.1 P.2 false false false x y := by
  decide +kernel

theorem chi_check41_010 : ∀ P ∈ chvTable 41 false true,
    ∀ x ∈ chiX true, ∀ y ∈ chiY false, chiTest 41 P.1 P.2 false true false x y := by
  decide +kernel

theorem chi_check41_100 : ∀ P ∈ chvTable 41 true false,
    ∀ x ∈ chiX false, ∀ y ∈ chiY false, chiTest 41 P.1 P.2 true false false x y := by
  decide +kernel

theorem chi_check41_101 : ∀ P ∈ chvTable 41 true false,
    ∀ x ∈ chiX false, ∀ y ∈ chiY true, chiTest 41 P.1 P.2 true false true x y := by
  decide +kernel

theorem chi_check41_110 : ∀ P ∈ chvTable 41 true true,
    ∀ x ∈ chiX true, ∀ y ∈ chiY false, chiTest 41 P.1 P.2 true true false x y := by
  decide +kernel

theorem chi_check41_111 : ∀ P ∈ chvTable 41 true true,
    ∀ x ∈ chiX true, ∀ y ∈ chiY true, chiTest 41 P.1 P.2 true true true x y := by
  decide +kernel

theorem chi_check53_000 : ∀ P ∈ chvTable 53 false false,
    ∀ x ∈ chiX false, ∀ y ∈ chiY false, chiTest 53 P.1 P.2 false false false x y := by
  decide +kernel

theorem chi_check53_010 : ∀ P ∈ chvTable 53 false true,
    ∀ x ∈ chiX true, ∀ y ∈ chiY false, chiTest 53 P.1 P.2 false true false x y := by
  decide +kernel

theorem chi_check53_100 : ∀ P ∈ chvTable 53 true false,
    ∀ x ∈ chiX false, ∀ y ∈ chiY false, chiTest 53 P.1 P.2 true false false x y := by
  decide +kernel

theorem chi_check53_101 : ∀ P ∈ chvTable 53 true false,
    ∀ x ∈ chiX false, ∀ y ∈ chiY true, chiTest 53 P.1 P.2 true false true x y := by
  decide +kernel

theorem chi_check53_110 : ∀ P ∈ chvTable 53 true true,
    ∀ x ∈ chiX true, ∀ y ∈ chiY false, chiTest 53 P.1 P.2 true true false x y := by
  decide +kernel

theorem chi_check53_111 : ∀ P ∈ chvTable 53 true true,
    ∀ x ∈ chiX true, ∀ y ∈ chiY true, chiTest 53 P.1 P.2 true true true x y := by
  decide +kernel

theorem chi_table {t M m : ℕ} {g a b : Bool} (ht : t = 41 ∨ t = 53)
    (gb : b = true → g = true) (pair : (M,m) ∈ chvTable t g a) :
    ∀ x ∈ chiX a, ∀ y ∈ chiY b, chiTest t M m g a b x y := by
  rcases ht with rfl|rfl <;> cases g <;> cases a <;> cases b
  · exact chi_check41_000 (M,m) pair
  · simp at gb
  · exact chi_check41_010 (M,m) pair
  · simp at gb
  · exact chi_check41_100 (M,m) pair
  · exact chi_check41_101 (M,m) pair
  · exact chi_check41_110 (M,m) pair
  · exact chi_check41_111 (M,m) pair
  · exact chi_check53_000 (M,m) pair
  · simp at gb
  · exact chi_check53_010 (M,m) pair
  · simp at gb
  · exact chi_check53_100 (M,m) pair
  · exact chi_check53_101 (M,m) pair
  · exact chi_check53_110 (M,m) pair
  · exact chi_check53_111 (M,m) pair

#print axioms chi_check41_000
#print axioms chi_check41_010
#print axioms chi_check41_100
#print axioms chi_check41_101
#print axioms chi_check41_110
#print axioms chi_check41_111
#print axioms chi_check53_000
#print axioms chi_check53_010
#print axioms chi_check53_100
#print axioms chi_check53_101
#print axioms chi_check53_110
#print axioms chi_check53_111
#print axioms chi_table

end FiveSeedForest
