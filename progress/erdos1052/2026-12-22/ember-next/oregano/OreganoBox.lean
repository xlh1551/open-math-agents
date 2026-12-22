import NarcissusUnbounded

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W I : ℕ} {α β γ δ : ℤ}

def OreganoBox (U R N k W : ℕ) (α : ℤ) (h : ℕ) : Prop :=
  SedgeBox U R N k α (2*W*h) ∧ SedgeBox U R N k ((R:ℤ)*α) (2*W^2*h)

theorem oregano_mono (b : OreganoBox U R N k W α h) (le : h≤m) :
    OreganoBox U R N k W α m :=
  ⟨sedge_mono b.1 (Nat.mul_le_mul_left _ le),sedge_mono b.2 (Nat.mul_le_mul_left _ le)⟩

theorem oregano_zero (dv : (U:ℤ)^k∣α) : OreganoBox U R N k W α h :=
  ⟨sedge_zero dv,sedge_zero (dvd_mul_of_dvd_right dv _)⟩

theorem oregano_one (rp : 0<R) (np : 2≤N) (bp : 0<B) (bm : B≤W^2)
    (sq : R^2=B*T) : OreganoBox (T+1) R N k W 1 1 := by
  have start := sedge_one (k:=k) rp (by omega : 0<N) (Nat.succ_pos T)
  have wp : 0<W := by by_contra! le;rw [show W=0 by omega] at bm;norm_num at bm;omega
  exact ⟨sedge_mono start (by omega),sedge_mono (sedge_radius start np bp sq) (by omega)⟩

theorem oregano_scale (c : ℤ) (b : OreganoBox U R N k W α h) :
    OreganoBox U R N k W (c*α) (c.natAbs*h) := by
  constructor
  · rw [mul_left_comm (2*W)]
    exact sedge_scale c b.1
  rw [mul_left_comm (R:ℤ),mul_left_comm (2*W^2)]
  exact sedge_scale c b.2

theorem oregano_add (a : OreganoBox U R N k W α h) (b : OreganoBox U R N k W β m) :
    OreganoBox U R N k W (α+β) (h+m) := by
  unfold OreganoBox
  rw [mul_add,mul_add,mul_add]
  exact ⟨sedge_add a.1 b.1,sedge_add a.2 b.2⟩

theorem oregano_sub (a : OreganoBox U R N k W α h) (b : OreganoBox U R N k W β m) :
    OreganoBox U R N k W (α-β) (h+m) := by
  simpa [sub_eq_add_neg] using oregano_add a (oregano_scale (-1) b)

#print axioms oregano_mono
#print axioms oregano_zero
#print axioms oregano_one
#print axioms oregano_scale
#print axioms oregano_add
#print axioms oregano_sub

end FiveSeedForest
