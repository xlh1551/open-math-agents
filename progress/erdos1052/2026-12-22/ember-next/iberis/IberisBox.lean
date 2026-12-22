import IberisCode

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def IbNear (e d B : ℕ) : Prop :=
  let u := elmDistance e (2*bayWidth d)
  PoppyBad e d ∧ hbSlack e u (e+4-4*bayHeight d)≤B*u

noncomputable def ibSet (N B : ℕ) : Finset ℕ :=
  (range (N+1)).filter fun e => ∃ d, IbNear e d B

def ibBox (M t B : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  range M ×ˢ (range t ×ˢ (range (2*B) ×ˢ range (4*B)))

def ibDecode (B : ℕ) (z : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  let u := z.1+1
  let g := z.2.1+1
  let k := (z.2.2.1+2*u)/g-2
  (k*u+z.2.2.2-2*B)/3

theorem ib_sqrt (le : u^2≤N) : u≤Nat.sqrt N := by
  by_contra! no
  have := Nat.mul_le_mul (show Nat.sqrt N+1≤u from no) (show Nat.sqrt N+1≤u from no)
  rw [sq] at le
  exact (not_lt_of_ge (this.trans le)) (Nat.lt_succ_sqrt N)

theorem ib_encode (up : 0<u) (width : u≤M) (gp : 3≤g) (top : g≤t)
    (small : a<2*B) (low : b<4*B) (alpha : a+2*u=(k+2)*g) (beta : k*u+b=3*e+2*B) :
    e ∈ (ibBox M t B).image (ibDecode B) := by
  refine mem_image.mpr ⟨(u-1,g-1,a,b),?_,?_⟩
  · exact mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),mem_product.mpr
      ⟨mem_range.mpr (by dsimp;omega),mem_product.mpr ⟨mem_range.mpr small,mem_range.mpr low⟩⟩⟩
  simp only [ibDecode,Nat.sub_add_cancel up,Nat.sub_add_cancel (by omega : 1≤g),alpha,
    Nat.mul_div_cancel _ (by omega : 0<g),Nat.add_sub_cancel,beta]
  omega

#print axioms ib_sqrt
#print axioms ib_encode

end FiveSeedForest
