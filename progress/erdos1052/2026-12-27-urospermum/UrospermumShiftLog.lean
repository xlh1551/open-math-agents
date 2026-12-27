import UrospermumShiftWord

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem uro_shift_r (pp : p.Prime) (shift : r=m*(p-1)+t)
    (mb : m<2^(b+1)) (tb : t<2^(b+1)) : r≤p*2^(b+1) := by
  have pos := pp.pos
  calc
    r = m*(p-1)+t := shift
    _ ≤ 2^(b+1)*(p-1)+2^(b+1) := Nat.add_le_add (Nat.mul_le_mul_right _ mb.le) tb.le
    _ = p*2^(b+1) := by rw [←Nat.mul_succ,show (p-1).succ=p by omega,mul_comm]

theorem uro_shift_small (pp : p.Prime) (fac : e=p*r) (shift : r=m*(p-1)+t)
    (tt : 7≤t) (mb : m<2^(b+1)) (tb : t<2^(b+1)) :
    Nat.log 2 e≤2*Nat.log 2 p+b+2 := by
  have pos := pp.pos
  have rp : 0<r := by omega
  have nz : e≠0 := by rw [fac];positivity
  have hi := Nat.lt_pow_succ_log_self (by decide : 1<2) p
  have bound : e<2^(2*Nat.log 2 p+b+2+1) := calc
    e = p*r := fac
    _ ≤ p*(p*2^(b+1)) := Nat.mul_le_mul_left _ (uro_shift_r pp shift mb tb)
    _ < 2^(Nat.log 2 p+1)*(2^(Nat.log 2 p+1)*2^(b+1)) :=
      Nat.mul_lt_mul_of_lt_of_le hi (Nat.mul_le_mul_right _ hi.le) (by positivity)
    _ = _ := by rw [←pow_add,←pow_add];congr 1;omega
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow nz bound)

theorem uro_shift_prod (pp : p.Prime) (shift : r=m*(p-1)+t)
    (mb : m<2^(b+1)) (tb : t<2^(b+1)) (ub : u+b+1≤2*K+8) :
    r*2^u≤256*p*(2^K)^2 := by
  have le := uro_shift_r pp shift mb tb
  calc
    _ ≤ p*2^(b+1)*2^u := Nat.mul_le_mul_right _ le
    _ = p*2^(b+1+u) := by rw [mul_assoc,←pow_add]
    _ ≤ p*2^(8+K*2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = _ := by rw [pow_add 2 8,pow_mul];ring

theorem uro_shift_log (pp : p.Prime) (fac : e=p*r) (shift : r=m*(p-1)+t)
    (tt : 7≤t) (mb : m<2^(b+1)) (tb : t<2^(b+1)) (eq : 2*b+1+K=B)
    (ub : elmDistance e (2*j)+5*b≤2*B+5)
    (du : elmDistance e (2*j)≤Nat.log 2 p+K) (dt : t≤Nat.log 2 p+K)
    (branch : 2*j≤e ∨ elmDistance e (2*j)+t≤Nat.log 2 p+K) : UroShiftFamily B e j := by
  have lim (x : ℕ) (h : x≤Nat.log 2 p+K) : 2^x<2*(p*2^K) := by
    have pp0 := pp.pos
    have nz : 0<p*2^K := by positivity
    calc
      2^x ≤ 2^(Nat.log 2 p+K) := Nat.pow_le_pow_right (by decide) h
      _ ≤ p*2^K := by rw [pow_add];exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 pp.ne_zero)
      _ < _ := by omega
  refine ⟨p,r,m,t,b,K,pp,fac,shift,tt,mb,tb,eq,lim _ du,lim _ dt,?_,
    uro_shift_prod pp shift mb tb (by omega)⟩
  rcases branch with low|both
  · exact Or.inl low
  right
  rw [←pow_add,add_comm t]
  exact lim _ both

#print axioms uro_shift_r
#print axioms uro_shift_small
#print axioms uro_shift_prod
#print axioms uro_shift_log

end FiveSeedForest
