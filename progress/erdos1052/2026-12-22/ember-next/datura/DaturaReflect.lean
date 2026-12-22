import CamasDelete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {S : Finset ℕ} {W C : ℤ} {f : ℕ → ℤ}

def dtReflect (L : ℕ) (S : Finset ℕ) := S.image (L - ·)

theorem dt_mem (L : ℕ) (hi : i ∈ S) : L-i ∈ dtReflect L S := mem_image.mpr ⟨_,hi,rfl⟩

theorem dt_middle (marks : XerMarked L u S) (big : u≤R) (rp : 0<R) :
    YaMiddle L R (dtReflect L S) := by
  intro G low stop
  by_contra no
  have lim := marks (L-6*G+1) (4*G) (by omega) (fun i hi => by
    by_contra! h
    exact no ⟨_,dt_mem L hi,by omega,by omega⟩)
  unfold XerLimits at lim
  omega

theorem dt_local (bad : PoppyBad e d) (len : L=bayWidth d-bayHeight d)
    (pos : 1≤W) (bound : |W|≤2^p) (start : |C|≤2^p)
    (coeff : ∀ i ∈ S, |f i|≤2^p) (few : S.card<2^(Nat.log 2 e+1)) (inside : S⊆range L)
    (nz : WwNonzero S (wwValue f))
    (rep : (2:ℤ)^L ∣ W*((2^bayWidth d-d:ℕ):ℤ)-(C+∑ i ∈ S, wwValue f i)) :
    YaLocal L (4*yaSpan e d p) (dtReflect L S) := by
  intro H hh T le high stop
  by_contra no
  let a := L-H-T
  have cut : a+H+T=L := by unfold a;omega
  have mark : a+T ∈ S := by
    obtain ⟨i,hi,eq⟩ := mem_image.mp hh
    have := mem_range.mp (inside hi)
    rwa [show a+T=i by omega]
  have gap : ∀ i ∈ S, i≤a → i≤a-2*T := by
    intro i hi small
    by_contra! lt
    exact no (.inl ⟨_,dt_mem L hi,by omega,by omega⟩)
  have pair : ∀ i ∈ cmHigh S a T, ∀ j ∈ cmHigh S a T, i+j≤a+L-2*T ∨ a+L≤ i+j := by
    intro i hi j hj
    obtain ⟨ip,il⟩ := mem_filter.mp hi
    obtain ⟨jp,jl⟩ := mem_filter.mp hj
    have := mem_range.mp (inside ip)
    have := mem_range.mp (inside jp)
    by_contra! h
    exact no (.inr ⟨_,dt_mem L ip,_,dt_mem L jp,by omega,by omega,by omega,by omega⟩)
  obtain ⟨l,Q,Y,base,_⟩ := ya_cast bad len.le rep
  rw [←len] at base
  exact cm_delete base le high stop cut (by unfold yaSpan;omega)
    pos bound start few coeff nz mark rep gap pair

#print axioms dt_mem
#print axioms dt_middle
#print axioms dt_local

end FiveSeedForest
