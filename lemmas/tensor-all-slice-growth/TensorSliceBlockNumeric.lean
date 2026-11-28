import TensorSliceBlock
import TensorRectangularBorderRect
namespace TensorSliceBlock.Numeric
open TensorRectangularBorder Function Matrix

structure Data where
  Y : ℕ → ℕ → ℕ
  Z : ℕ → ℕ → ℕ
  x : ℕ → ℕ → ℕ
  y : ℕ → ℕ → ℕ
  z : ℕ → ℕ → ℕ

def width (n b : ℕ) := n+(b+2)+(b+3)
def columns (n p b r : ℕ) := p*width n b+4*r
def rows (p b : ℕ) := p*(2*b+2*(b+1)+4)
def col (n p b r i : ℕ) (hp : 0<p) : Fin (columns n p b r) :=
  ⟨i % columns n p b r,Nat.mod_lt _ (by unfold columns width; positivity)⟩
def oldOff (n p b t : ℕ) := p*width n b+4*t

def localTerms (D : Data) (n p b r i j k : ℕ) (hp : 0<p) :
    List (Fin (columns n p b r) × ℕ) :=
  let ix := col n p b r
  let off := i*width n b
  let u := List.ofFn fun t : Fin n => (ix (off+t.val) hp, D.Y t j*D.Z t k)
  let v := (ix (off+n+j) hp,D.Z i k)
  let w := (ix (off+n+(b+2)+k) hp,D.Y i j)
  let old := List.ofFn fun t : Fin r =>
    if j<2 ∧ 2≤k then (ix (oldOff n p b t+j) hp,D.x t i*D.z t (k-2))
    else if 2≤j ∧ k<2 then (ix (oldOff n p b t+2+k) hp,D.x t i*D.y t (j-2))
    else (ix 0 hp,0)
  u ++ [v,w] ++ old

def rowTerms (D : Data) (n p b r s : ℕ) (hp : 0<p) :=
  let q := decode b (b+1) s
  localTerms D n p b r q.1 q.2.1 q.2.2 hp

def table (D : Data) (n p b r : ℕ) (hp : 0<p) : Matrix (Fin (rows p b)) (Fin (columns n p b r)) ℕ :=
  fun i j => coeff (rowTerms D n p b r i hp) j

theorem onto (D : Data) (n p b r : ℕ) (hp : 0<p) (word quot : ℕ → ℕ)
    (digits : ∀ j : Fin (columns n p b r), TensorRadix.smallDigits 67108864 32 (rows p b) (word j) = true)
    (qd : ∀ i : Fin (rows p b), TensorRadix.smallDigits 67108864 1048576 (rows p b) (quot i) = true)
    (mass : ∀ i : Fin (rows p b), sparseDot (rowTerms D n p b r i hp) (fun _ => 1: _ → ℕ)*32 < 67108864)
    (cert : ∀ i : Fin (rows p b), sparseDot (rowTerms D n p b r i hp) (fun j => word j.val) =
      67108864^i.val + 31*quot i) :
    Surjective ((table D n p b r hp).map (Nat.castRingHom ℂ)).mulVec := by
  letI : Fact (Nat.Prime 31) := ⟨by decide⟩
  apply TensorRadix.complex_of_modular_inverse 31
  apply TensorRadix.packed_right_inverse 31 67108864 (rows p b) (by decide) 32 1048576 _
    (fun j => word j.val) (fun i => quot i.val) digits qd _ (by decide)
  · intro i
    exact (sparse_eq (rowTerms D n p b r i hp) (fun j => word j.val)).trans (cert i)
  · intro i
    have eq := sparse_eq (rowTerms D n p b r i hp) (fun _ => 1 : _ → ℕ)
    simp only [Nat.cast_id,Nat.mul_one] at eq
    change (∑ j, coeff (rowTerms D n p b r i hp) j)*32 < _
    rw [eq]
    exact mass i

def owner {p n : ℕ} (h : p≤n) (i : Fin p) : Fin n := i.castLE h

def index (p b i j k : ℕ) (hp : 0<p) : Fin (rows p b) :=
  ⟨encode b (b+1) i j k % rows p b,Nat.mod_lt _ (by unfold rows; positivity)⟩

theorem block (D : Data) (n p b r : ℕ) (hp : 0<p) (hn : p≤n)
    (safe : ∀ i : Fin p, D.Y i 0 ≠ 0 ∧ D.Z i 0 ≠ 0)
    (ok : ∀ (i : Fin p) (j : Fin 2 ⊕ Fin b) (k : Fin 2 ⊕ Fin (b+1)),
      (j.isLeft=true ∨ k.isLeft=true) →
      decode b (b+1) (index p b i (tag j) (tag k) hp) = (i.val,tag j,tag k))
    (surj : Surjective ((table D n p b r hp).map (Nat.castRingHom ℂ)).mulVec) :
    Feasible (Fin b) (Fin (b+1)) (Fin r) (owner hn) := by
  let P (t : Fin n) : Point (Fin b) (Fin (b+1)) :=
    ⟨fun j => D.Y t j,fun j => D.Y t (2+j.val),fun k => D.Z t k,fun k => D.Z t (2+k.val)⟩
  let old (s : Fin r) : Old (Fin p) (Fin b) (Fin (b+1)) :=
    ⟨fun i => D.x s i,fun j => D.y s j,fun k => D.z s k⟩
  refine ⟨P,old,fun i => ⟨Nat.cast_ne_zero.mpr (safe i).1,Nat.cast_ne_zero.mpr (safe i).2⟩,?_⟩
  intro K L R
  let tar (i : Fin p) : (Fin 2 ⊕ Fin b) → (Fin 2 ⊕ Fin (b+1)) → ℂ :=
    fun j k => match j,k with
    | .inl a,.inl c => K i a c
    | .inl a,.inr c => L i a c
    | .inr a,.inl c => R i a c
    | .inr _,.inr _ => 0
  let target (s : Fin (rows p b)) :=
    let q := decode b (b+1) s
    tar ⟨q.1%p,Nat.mod_lt _ hp⟩ (untag b q.2.1) (untag (b+1) q.2.2)
  obtain ⟨f,hf⟩ := surj target
  let get (x : ℕ) := f (col n p b r x hp)
  let off (i : Fin p) := i.val*width n b
  have eq (i : Fin p) (j : Fin 2 ⊕ Fin b) (k : Fin 2 ⊕ Fin (b+1)) (hk : j.isLeft=true ∨ k.isLeft=true) :
      tar i j k = sparseDot (localTerms D n p b r i.val (tag j) (tag k) hp) f := by
    let s := index p b i.val (tag j) (tag k) hp
    have dec := ok i j k hk
    have a := congrFun hf s
    change (∑ t, ((coeff (rowTerms D n p b r s hp) t : ℕ):ℂ)*f t) = target s at a
    rw [sparse_eq] at a
    have et : target s = tar i j k := by
      simp only [target,s,dec,untag_tag]
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [← et,a.symm]
    simp only [rowTerms,s,dec]
  refine ⟨fun i t => get (off i+t.val),fun i j => get (off i+n+j.val),
    fun i k => get (off i+n+(b+2)+k.val),fun i j => get (off i+n+(2+j.val)),
    fun i k => get (off i+n+(b+2)+(2+k.val)),fun s j => get (oldOff n p b s+j.val),
    fun s k => get (oldOff n p b s+2+k.val),?_,?_,?_⟩
  · intro i j k
    have h := eq i (.inl j) (.inl k) (Or.inl rfl)
    simpa [localTerms,dot_append,sparseDot,List.sum_ofFn,tag,tar,P,owner,off,get,
      Nat.not_le_of_lt j.isLt,Nat.not_le_of_lt k.isLt,j.isLt,k.isLt,mul_comm,mul_left_comm,mul_assoc,add_assoc] using h
  · intro i j k
    have h := eq i (.inl j) (.inr k) (Or.inl rfl)
    simpa [localTerms,dot_append,sparseDot,List.sum_ofFn,tag,tar,P,old,owner,off,get,
      j.isLt,Nat.not_le_of_lt j.isLt,mul_comm,mul_left_comm,mul_assoc,add_assoc] using h
  · intro i j k
    have h := eq i (.inr j) (.inl k) (Or.inr rfl)
    simpa [localTerms,dot_append,sparseDot,List.sum_ofFn,tag,tar,P,old,owner,off,get,
      k.isLt,Nat.not_le_of_lt k.isLt,mul_comm,mul_left_comm,mul_assoc,add_assoc] using h

end TensorSliceBlock.Numeric
#print axioms TensorSliceBlock.Numeric.onto
#print axioms TensorSliceBlock.Numeric.block
