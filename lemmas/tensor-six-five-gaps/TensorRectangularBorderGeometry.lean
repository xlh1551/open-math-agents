import TensorRectGrowth
import TensorPrimeLift
import Mathlib.Algebra.BigOperators.Fin
namespace TensorRectangularBorder
open Function Matrix
open scoped BigOperators

/-- Natural coefficients of the extra points and the old points. -/
structure Points where
  X : ℕ → ℕ → ℕ
  Y : ℕ → ℕ → ℕ
  Z : ℕ → ℕ → ℕ
  x : ℕ → ℕ → ℕ
  y : ℕ → ℕ → ℕ
  z : ℕ → ℕ → ℕ

def pointWidth (d m n : ℕ) := (d+1)+(m+2)+(n+2)
def nCols (d m n r : ℕ) := (d+1)*pointWidth d m n+4*r
def nRows (d m n : ℕ) := (d+1)*(2*m+2*n+4)
def column (d m n r c : ℕ) : Fin (nCols d m n r) :=
  ⟨c % nCols d m n r, Nat.mod_lt _ (by unfold nCols pointWidth; positivity)⟩
def baseOff (d m n t : ℕ) := (d+1)*pointWidth d m n+4*t

def extraTerms (D : Points) (d m n r i j k t : ℕ) : List (Fin (nCols d m n r) × ℕ) :=
  let off := t*pointWidth d m n
  [(column d m n r (off+i), D.Y t j*D.Z t k),
   (column d m n r (off+(d+1)+j), D.X t i*D.Z t k),
   (column d m n r (off+(d+1)+(m+2)+k),D.X t i*D.Y t j)]

def oldTerm (D : Points) (d m n r i j k t : ℕ) : Fin (nCols d m n r) × ℕ :=
  if j<2 ∧ 2≤k then (column d m n r (baseOff d m n t+j),D.x t i*D.z t (k-2))
  else if 2≤j ∧ k<2 then (column d m n r (baseOff d m n t+2+k),D.x t i*D.y t (j-2))
  else (column d m n r 0,0)

def terms (D : Points) (d m n r i j k : ℕ) :=
  (List.ofFn fun t : Fin (d+1) => extraTerms D d m n r i j k t).flatten ++
  List.ofFn fun t : Fin r => oldTerm D d m n r i j k t

def sparseDot {J R : Type*} [Semiring R] (s : List (J × ℕ)) (v : J → R) : R :=
  (s.map fun q => (q.2:R)*v q.1).sum

def coeff {J : Type*} [DecidableEq J] (s : List (J × ℕ)) (j : J) : ℕ :=
  (s.map fun q => if q.1=j then q.2 else 0).sum

theorem sparse_eq {J R : Type*} [Fintype J] [DecidableEq J] [Semiring R]
    (s : List (J × ℕ)) (v : J → R) :
    (∑ j, (coeff s j : R)*v j) = sparseDot s v := by
  induction s with
  | nil => simp [coeff,sparseDot]
  | cons q s ih =>
    simp only [coeff,List.map_cons,List.sum_cons,Nat.cast_add,add_mul,Finset.sum_add_distrib]
    change _+(∑ j, (coeff s j:R)*v j) = _
    rw [ih]
    simp [sparseDot,apply_ite,ite_mul]

def decode (m n s : ℕ) : ℕ × ℕ × ℕ :=
  let width := 2*m+2*n+4
  let rem := s%width
  if rem<2*(n+2) then (s/width,rem/(n+2),rem%(n+2))
  else (s/width,2+(rem-2*(n+2))/2,(rem-2*(n+2))%2)

def encode (m n i j k : ℕ) := i*(2*m+2*n+4) +
  if j<2 then j*(n+2)+k else 2*(n+2)+(j-2)*2+k

def atRow (D : Points) (d m n r s : ℕ) :=
  let row := decode m n s
  terms D d m n r row.1 row.2.1 row.2.2

def mat (D : Points) (d m n r : ℕ) : Matrix (Fin (nRows d m n)) (Fin (nCols d m n r)) ℕ :=
  fun i j => coeff (atRow D d m n r i) j

theorem onto_of_certificate (D : Points) (d m n r : ℕ) (word quot : ℕ → ℕ)
    (digits : ∀ j : Fin (nCols d m n r), TensorRadix.smallDigits 67108864 32 (nRows d m n) (word j) = true)
    (qd : ∀ i : Fin (nRows d m n), TensorRadix.smallDigits 67108864 1048576 (nRows d m n) (quot i) = true)
    (mass : ∀ i : Fin (nRows d m n), sparseDot (atRow D d m n r i) (fun _ => 1: _ → ℕ)*32<67108864)
    (cert : ∀ i : Fin (nRows d m n), sparseDot (atRow D d m n r i) (fun j => word j.val) =
      67108864^i.val+31*quot i) :
    Surjective ((mat D d m n r).map (Nat.castRingHom ℂ)).mulVec := by
  letI : Fact (Nat.Prime 31) := ⟨by decide⟩
  apply TensorRadix.complex_of_modular_inverse 31
  refine TensorRadix.packed_right_inverse 31 67108864 (nRows d m n) (by decide) 32 1048576 _
    (fun j => word j.val) (fun i => quot i.val) digits qd ?_ (by decide) ?_
  · intro i
    have eq := sparse_eq (atRow D d m n r i) (fun _ => 1 : _ → ℕ)
    simp only [Nat.cast_id,Nat.mul_one] at eq
    change (∑ j, coeff (atRow D d m n r i) j)*32 < _
    rw [eq]
    exact mass i
  · intro i
    exact (sparse_eq (atRow D d m n r i) (fun j => word j.val)).trans (cert i)

#print axioms onto_of_certificate
end TensorRectangularBorder
