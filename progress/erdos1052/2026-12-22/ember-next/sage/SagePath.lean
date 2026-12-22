import SageLow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem sage_exclude (side : Odd e ∨ 2*j≤e) (res : d%3=1) (below : d<2^j) :
    ¬RoseException e d j h := by
  rintro (⟨u,_,eq,⟨rfl,rfl⟩|⟨rfl,form⟩⟩|⟨_,_,rfl,_⟩)
  · omega
  · have odd : Odd e := side.resolve_right (by omega)
    have ou : Odd u := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp odd;omega)
    have even : 2^(2*u) ≡ 1 [MOD 3] := by
      rw [pow_mul]
      simpa only [one_pow] using (show 2^2 ≡ 1 [MOD 3] by decide).pow u
    have three : 3∣2^u+1 := by simpa only [one_pow] using ou.nat_add_dvd_pow_add_pow 2 1
    change 2^(2*u)%3=1%3 at even
    omega
  omega

theorem sage_path (side : Odd e ∨ 2*j≤e) (res : d%3=1) (big : 1<d)
    (dv : d∣2^e+1) (proper : d<2^e+1) (hp : 3≤h) (below : d<2^j)
    (near : (2^j-d)*2^h≤2*2^j) :
    (2*h-3)^2<j*(e-j) := by
  have close : elmDistance d (2^j)*2^(h-1)≤2^j := by
    rw [show elmDistance d (2^j)=2^j-d by unfold elmDistance;omega]
    apply le_of_mul_le_mul_right _ (by decide : 0<2)
    rw [mul_assoc,←pow_succ,Nat.sub_add_cancel (by omega : 1≤h),mul_comm (2^j)]
    exact near
  rw [show 2*h-3=2*(h-1)-1 by omega]
  exact (rose_geometric big dv proper (by omega) close).resolve_right (sage_exclude side res below)

#print axioms sage_exclude
#print axioms sage_path

end FiveSeedForest
