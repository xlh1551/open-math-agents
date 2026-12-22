import KaleInterval

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Z : ℤ}

theorem kale_word_of_mod (ok : Ivy x) (eq : D=2^t)
    (md : (x:ℤ) ≡ Z [ZMOD (D:ℤ)*131072]) :
    kaleWord 13 (Z/D%131072).toNat=true := by
  have nz : (D:ℤ)≠0 := by rw [eq];positivity
  obtain ⟨m,rfl⟩ := Int.modEq_iff_add_fac.mp md
  rw [mul_assoc,Int.add_mul_ediv_left _ _ nz,Int.add_mul_emod_self_left]
  have cast : ((↑x:ℤ)/D%131072).toNat=x/D%131072 := by
    have step : (↑x:ℤ)/D%131072=((x/D%131072 : ℕ):ℤ) := by norm_cast
    rw [step,Int.toNat_natCast]
  rw [cast,eq]
  exact kale_valid ok 13 t

theorem kale_round (neg : Bool) (dp : 0<D)
    (err : |kaleSign neg Z-(C:ℤ)|≤(E:ℤ)*D) :
    |kaleSign neg (Z/D)*(D:ℤ)-(C:ℤ)|≤((E+1 : ℕ):ℤ)*D := by
  have pos : (0:ℤ)<D := by exact_mod_cast dp
  have a := Int.emod_add_mul_ediv Z D
  rw [mul_comm (D:ℤ)] at a
  have b := Int.emod_nonneg Z pos.ne'
  have c := Int.emod_lt_of_pos Z pos
  rw [Int.natCast_add,Int.natCast_one,add_mul,one_mul,abs_le]
  rw [abs_le] at err
  cases neg <;> simp only [kaleSign,Bool.false_eq_true,if_false,if_true,neg_mul] at * <;> omega

theorem kale_block {S : ℤ} (neg : Bool) (dp : 0<d) (ok : Ivy (d-1))
    (eq : D=2^t) (ip : 0 < i)
    (low : n*H≤256*N) (high : 256*N≤(n+1)*H) (id : R*H^i=256*D)
    (cap : kaleBounds n k i (E+1))
    (err : |kaleSign neg (S-1)-((k*N^i*R : ℕ):ℤ)|≤(E:ℤ)*D)
    (md : (d:ℤ) ≡ S [ZMOD (D:ℤ)*131072]) :
    kaleHit neg n k i (E+1)=true := by
  have pos : 0<D := by rw [eq];positivity
  have hit := md.sub_right 1
  rw [show (d:ℤ)-1=((d-1 : ℕ):ℤ) by omega] at hit
  exact kale_interval neg pos ip low high id cap (kale_round neg pos err)
    (kale_word_of_mod ok eq hit)

#print axioms kale_word_of_mod
#print axioms kale_round
#print axioms kale_block

end FiveSeedForest
