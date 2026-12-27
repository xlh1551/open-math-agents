import TithoniaAll

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def tclGap (N m u v c : ℕ) := N+1-v-c*u-m
def tclSide (u c : ℕ) := if c=0 then 1 else 2^u

theorem tcl_slack (hs : h+1=m+g) (alt : C=1 ∨ C=2^u)
    (sq : T^2=2^h) (ct : C*T^2≤2^N) :
    ∃ v c : ℕ, v<N+1 ∧ c<2 ∧ tclGap N m u v c=g ∧ tclSide u c=C ∧ C*T^2=2^(N-v) := by
  rcases alt with rfl|rfl
  · rw [sq,one_mul] at ct
    have := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp ct
    refine ⟨N-h,0,by omega,by decide,?_,rfl,?_⟩
    · rw [tclGap,zero_mul];omega
    rw [sq,one_mul,show N-(N-h)=h by omega]
  rw [sq,←pow_add] at ct
  have := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp ct
  refine ⟨N-(u+h),1,by omega,by decide,?_,rfl,?_⟩
  · rw [tclGap,one_mul];omega
  rw [sq,←pow_add,show N-(N-(u+h))=u+h by omega]

def tclY (N U : ℕ) := (N+1)*2^((U+1)/2)
def tclLen (N U K v : ℕ) := tclY N U + 2^(K-v)

theorem tcl_index (large : 2^A≤p) (mz : m+1≤64*m^2) (mn : m≤A+K)
    (gap : r=m*p+g) (gp : g≤p) (le : u≤U) (ou : u%2=1)
    (hh : H=2^((u+1)/2)) (hp : H≤p) (td : T≤p)
    (small : 16*q^2<2^u*(p*r)) (slack : C*T^2=2^((A+K)-v))
    (zero : a=0 ∨ b=0) (sg : E=2*H*T ∧ F=0 ∨ E=0 ∧ F=2*H*T)
    (eq : q+E+8*p*b=1+2^u+2*C*T^2+F+8*p*a) :
    max a b<tclLen (A+K) U K v := by
  have bl : 1+2^u≤H^2 := by
    rw [hh,←pow_mul,show (u+1)/2*2=u+1 by omega,pow_succ]
    have : 0<(2:ℕ)^u := by positivity
    omega
  have hd : H≤2^((U+1)/2) := by rw [hh];exact Nat.pow_le_pow_right (by decide) (by omega)
  have hy : H≤tclY (A+K) U := hd.trans (Nat.le_mul_of_pos_left _ (by omega))
  have my : m*H≤tclY (A+K) U := Nat.mul_le_mul (by omega) hd
  have qx := (sld_small mz gap gp small (show 2^u≤H^2 by omega)).trans_le
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left p my))
  have bx : 1+2^u≤p*tclY (A+K) U := by rw [sq] at bl;exact bl.trans (Nat.mul_le_mul hp hy)
  have ht : H*T≤p*tclY (A+K) U := by rw [mul_comm];exact Nat.mul_le_mul td hy
  have dx : C*T^2≤p*2^(K-v) := by
    rw [slack]
    calc
      _ ≤ 2^(A+(K-v)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := by rw [pow_add];exact Nat.mul_le_mul_right _ large
  rw [mul_assoc 2 C,mul_assoc 8 p b,mul_assoc 8 p a] at eq
  have et : E≤2*(H*T) ∧ F≤2*(H*T) := by
    rw [mul_assoc 2 H] at sg
    omega
  clear sg
  apply Nat.lt_of_mul_lt_mul_left (a:=p)
  rw [tclLen,mul_add]
  rcases zero with ha|hb
  · rw [ha,mul_zero] at eq
    rw [ha,max_eq_right (Nat.zero_le _)]
    omega
  rw [hb,mul_zero] at eq
  rw [hb,max_eq_left (Nat.zero_le _)]
  have bound := add_lt_add_of_lt_of_le qx (et.1.trans (Nat.mul_le_mul_left _ ht))
  rw [←add_mul,show (2:ℕ)+2=4 by decide] at bound
  rw [mul_zero,add_zero] at eq
  rw [eq] at bound
  have f := (Nat.le_add_left _ _).trans_lt bound
  omega

#print axioms tcl_slack
#print axioms tcl_index

end FiveSeedForest
