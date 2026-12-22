import BalsamRoot

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {D W C q B N : ℤ}

theorem bm_taylor (base : CrocusBase j l c L D q C)
    (large : c+8≤R) (time : 4*R≤T) (size : H+3*T≤L)
    (high : 3*T≤H) (pos : a+H+T=L) (scale : k=a+L)
    (wp : 1≤W) (wb : |W|≤2^p)
    (bz : B≠0) (dv : (2:ℤ)^a ∣ B)
    (sizeB : |B|≤2^(a+T+s+1+p)) (budget : c+2*s+2*p+8≤R)
    (tiny : |N|≤2^(k-2*T+R+1)) (res : (2:ℤ)^k ∣
      2^l*(W*D-B)^2+W*q*(W*D-B)+W^2*C-N) : False := by
  have wd := base.width
  have mult := dvd_mul_of_dvd_left (pow_dvd_pow (2:ℤ) (by omega : k≤j)) (W^2*q)
  let M := 2^j*(W^2*q)-(2^l*(W*D-B)^2+W*q*(W*D-B)+W^2*C-N)
  have mz : (2:ℤ)^k∣M := dvd_sub mult res
  have id : (B*W)*(2^(l+1)*D+q)-M=2^l*B^2-N := by
    unfold M
    rw [pow_succ]
    linear_combination W^2*base.main
  have pow : |(2:ℤ)^l|≤2^l := (abs_of_pos (by positivity)).le
  have sqb := crocus_prod pow (crocus_prod sizeB sizeB)
  rw [←sq] at sqb
  have ll := base.left
  apply bm_root base large time (by omega) scale
    ((crocus_prod sizeB wb).trans (crocus_pow (by omega))) (dvd_mul_of_dvd_left dv _)
    (mul_ne_zero bz (by omega)) mz
  rw [id,sub_eq_add_neg]
  rw [←abs_neg N] at tiny
  exact (crocus_sum sqb tiny).trans (crocus_pow (by omega))

#print axioms bm_taylor

end FiveSeedForest
