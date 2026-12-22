import HibiscusMod

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hibiscus_size {K L W : ℕ} (wp : 0<W)
    (cap : K<2^k) (lim : L<2^l) (hw : K^3*L+1=2^r*W)
    (disj : 2^t<W ∨ 2^t<3*L) :
    r≤3*k+l ∧ (r+t<3*k+l ∨ t<l+2) := by
  have cmp : K^3*L<2^(3*k+l) := by
    rw [pow_add,mul_comm 3, pow_mul]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left cap (by decide : (3:ℕ)≠0)) lim
  have le : 2^r*W≤2^(3*k+l) := by omega
  have ix := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    ((Nat.le_mul_of_pos_right _ wp).trans le)
  refine ⟨ix,?_⟩
  rcases disj with a|b
  · left
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    rw [pow_add]
    exact (Nat.mul_lt_mul_of_pos_left a (by positivity)).trans_le le
  right
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
  rw [pow_add]
  omega

theorem hibiscus_scale {K L W T : ℕ} (kp : 0<K) (lp : 0<L) (wp : 0<W)
    (cap : K*2^a<2^(r+3*T)) (lim : L*2^a<2^(4*T+1))
    (hw : K^3*L+1=2^r*W) (hit : 2^min r (a-2*r)<W ∨ 2^min r (a-2*r)<3*L) :
    4*a≤2*r+13*T+1 ∧
      (min r (a-2*r)+4*a<2*r+13*T+1 ∨ min r (a-2*r)+a<4*T+3) := by
  obtain ⟨ka,ks⟩ := rose_exp kp cap
  obtain ⟨la,ls⟩ := rose_exp lp lim
  have := hibiscus_size wp ks ls hw hit
  omega

#print axioms hibiscus_size
#print axioms hibiscus_scale

end FiveSeedForest
