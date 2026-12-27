import AbutilonNorm

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem abt_ratio_square (ml : 3≤m) (mk : m≤2*k) (tt : t+1=2*k) (tu : t≤u) :
    (m+t)^2≤4*m*2^u := by
  have eg : (t+1)%2=0 := by omega
  calc
    _ ≤ (2*(t+1))^2 := Nat.pow_le_pow_left (by omega) _
    _ = 4*(t+1)^2 := by ring
    _ ≤ 4*2^(t+1) := Nat.mul_le_mul_left _ (oncPrior_myrtle_g eg)
    _ = 8*2^t := by rw [pow_succ];ring
    _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) tu)

theorem abt_q_bound (mp : 0 < m) (bp : 0 < B) (rm : r≤m*p)
    (sq : (m+t)^2≤4*m*B) (small : 16*q^2<B*(p*r)) : 2*(m+t)*q<m*B*p := by
  apply (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  calc
    _ = (m+t)^2*(4*q^2) := by ring
    _ ≤ (4*m*B)*(4*q^2) := Nat.mul_le_mul_right _ sq
    _ = m*B*(16*q^2) := by ring
    _ < m*B*(B*(p*r)) := Nat.mul_lt_mul_of_pos_left small (by positivity)
    _ ≤ m*B*(B*(p*(m*p))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ rm))
    _ = _ := by ring

theorem abt_z_bound (pp : 0 < p) (bb : 2≤B) (mb : 2≤M)
    (dm : D≤M) (ds : D^2=2*M) (hb : H≤B) (large : 2*B≤q)
    (lim : 2*(m+t)*q<m*B*p) (eq : M*q+D*H+p*b=M*(1+B)+B+p*a) :
    b≤a ∧ 4*((m+t)*a)≤m*D^2*B+4*((m+t)*b) := by
  have cut : M+B≤M*B := calc
    _ ≤ M+2*(B-1) := by omega
    _ ≤ M+M*(B-1) := Nat.add_le_add_left (Nat.mul_le_mul_right _ mb) _
    _ = _ := by rw [add_comm,←Nat.mul_succ,show (B-1).succ=B by omega]
  have lhs : M*(1+B)+B≤M*q := by
    apply le_trans _ (Nat.mul_le_mul_left M large)
    rw [mul_add,mul_one,mul_left_comm M 2]
    omega
  have rhs : D*H≤M*(1+B)+B :=
    (Nat.mul_le_mul dm (show H≤1+B by omega)).trans (Nat.le_add_right _ _)
  have ba : b≤a := Nat.le_of_mul_le_mul_left (by omega : p*b≤p*a) pp
  have upper : p*(a-b)≤M*q := by rw [Nat.mul_sub];omega
  have hit : 4*((m+t)*(a-b))≤m*D^2*B := by
    apply Nat.le_of_mul_le_mul_left _ pp
    calc
      _ = 4*(m+t)*(p*(a-b)) := by ring
      _ ≤ 4*(m+t)*(M*q) := Nat.mul_le_mul_left _ upper
      _ = 2*M*(2*(m+t)*q) := by ring
      _ ≤ 2*M*(m*B*p) := Nat.mul_le_mul_left _ lim.le
      _ = _ := by rw [ds];ring
  have split : (m+t)*(a-b)+(m+t)*b=(m+t)*a := by
    rw [←mul_add,Nat.sub_add_cancel ba]
  exact ⟨ba,by omega⟩

theorem abt_estimate (pp : 0 < p) (ml : 3≤m) (rm : r≤m*p) (mk : m≤2*k)
    (tt : t+1=2*k) (tu : t≤u) (dd : D=2^k) (mm : M=2^t) (hh : H=2^((u+1)/2))
    (large : 2*2^u≤q) (small : 16*q^2<2^u*(p*r))
    (eq : M*q+D*H+p*b=M*(1+2^u)+2^u+p*a) :
    m*D^2*H+(abtL m t D (2^u) H a b).natAbs≤m*D^2*2^u ∧
      (2*k+1≤u → 0≤abtL m t D (2^u) H a b) := by
  have bb : 2≤2^u := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1≤u by omega)
  have mb : 2≤M := by rw [mm];exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1≤t by omega)
  have dm : D≤M := by rw [dd,mm];exact Nat.pow_le_pow_right (by decide) (by omega)
  have ds : D^2=2*M := by rw [dd,mm,←pow_mul,←pow_succ',show k*2=t+1 by omega]
  have hb : 2*H≤2^u := by
    rw [hh,←pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have dh : D*H≤2*2^u := by
    rw [dd,hh,←pow_add,←pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have lim := abt_q_bound (by omega) (by omega) rm (abt_ratio_square ml mk tt tu) small
  obtain ⟨ba,bound⟩ := abt_z_bound pp bb mb dm ds (by omega) large lim eq
  have lo := Nat.mul_le_mul_left (m+t) ba
  have w : 2*(m*D^2*H)≤m*D^2*2^u := by
    rw [mul_left_comm 2 (m*D^2)]
    exact Nat.mul_le_mul_left _ hb
  have j : 4*(m*2^u)≤m*D^2*2^u := by
    rw [←mul_assoc,mul_comm 4 m]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m (by omega))
  have l : m*D*H≤2*(m*2^u) := by
    rw [mul_assoc,mul_left_comm 2 m]
    exact Nat.mul_le_mul_left _ dh
  unfold abtL
  refine ⟨by omega,?_⟩
  intro high
  have more : D*H≤2^u := by
    rw [dd,hh,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have sign : m*D*H≤m*2^u := by rw [mul_assoc];exact Nat.mul_le_mul_left _ more
  omega

#print axioms abt_ratio_square
#print axioms abt_q_bound
#print axioms abt_z_bound
#print axioms abt_estimate

end FiveSeedForest
