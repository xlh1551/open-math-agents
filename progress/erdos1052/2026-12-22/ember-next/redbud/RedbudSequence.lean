import RedbudReturn

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {f : ℕ → ℕ} {ξ : ℤ} {J : ℕ}

theorem redbud_sequence (bad : PoppyBad e d) (legal : Ivy (d-1)) (H : Osmanthus D G T l)
    (cube : D∣(2^l-1)^3)
    (cop : D.Coprime ξ.natAbs) (inv : (D:ℤ)*d ≡ ξ [ZMOD 2^J])
    (sz : ξ.natAbs<2^a) (room : a+226*(l*8192)+3≤J)
    (length : 8192≤N)
    (path : ∀ i≤N+1, Primrose D d J ξ (a+l*i) (f i)) :
    let L := 2^l-1
    let g := redbudDelta D L f
    (∀ i≤N, g i<D) ∧ (∀ i≤N, g i+i*(L^2*f 0) ≡ g 0 [MOD D]) ∧
    (∀ i, 0 < i → i≤8192 → g i≠g 0) := by
  intro L g
  have steps (i : ℕ) (hi : i≤N) : f i ≡ (1+L)*f (i+1) [MOD D] := by
    have r := path (i+1) (by omega)
    rw [show a+l*(i+1)=a+l*i+l by ring] at r
    have lp := Nat.one_le_pow l 2 (by decide)
    rw [show 1+L=2^l by unfold L;omega]
    exact primrose_shift H.odd (path i (by omega)) r
  refine ⟨fun _ _ => Nat.mod_lt _ H.odd.pos,fun _ hi => redbud_affine cube steps hi,?_⟩
  intro i ip it back
  have ret := redbud_return H.odd (path 1 (by omega)) (path (i+1) (by omega)) back
  have hit := redbud_short bad legal H cop inv sz ip ret
  have := Nat.mul_le_mul_left l it
  omega

#print axioms redbud_sequence

end FiveSeedForest
