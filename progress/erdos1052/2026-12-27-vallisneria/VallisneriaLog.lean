import VallisneriaHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem vls_small (pp : p.Prime) (fac : e=p*r) (shift : r+t=m*(p-1))
    (rp : 1≤r) (mb : m<2^(b+1)) :
    Nat.log 2 e≤2*Nat.log 2 p+b+2 := by
  have pos := pp.pos
  have boundr : r≤p*2^(b+1) := calc
    r ≤ m*(p-1) := by omega
    _ ≤ 2^(b+1)*p := Nat.mul_le_mul mb.le (Nat.sub_le _ _)
    _ = _ := mul_comm _ _
  have nz : e≠0 := by rw [fac];positivity
  have hi := Nat.lt_pow_succ_log_self (by decide : 1<2) p
  have bound : e<2^(2*Nat.log 2 p+b+2+1) := calc
    e = p*r := fac
    _ ≤ p*(p*2^(b+1)) := Nat.mul_le_mul_left _ boundr
    _ < 2^(Nat.log 2 p+1)*(2^(Nat.log 2 p+1)*2^(b+1)) :=
      Nat.mul_lt_mul_of_lt_of_le hi (Nat.mul_le_mul_right _ hi.le) (by positivity)
    _ = _ := by rw [←pow_add,←pow_add];congr 1;omega
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow nz bound)

theorem vls_full (ok : VlsConclusion T U V k G K B e j h)
    (pp : p.Prime) (fac : e=p*r) (mb : m<2^(b+1)) (tb : t<2^(b+1)) (eq : 2*b+1+L=B)
    (branch : VlsBranch p r m t (elmDistance e (2*j)) e j W L) (lim : W+5*b≤2*B+15) :
    4*h+Nat.log 2 e≤e+15 := by
  have est := ok.2 p W L ⟨r,m,t,b,pp,fac,mb,tb,eq,branch⟩
  have small : Nat.log 2 e≤2*Nat.log 2 p+b+2 := by
    rcases branch with ⟨shift,tt,_⟩|⟨shift,_,rp,_⟩
    · exact uro_shift_small pp fac shift tt mb tb
    exact vls_small pp fac shift rp mb
  omega

#print axioms vls_small
#print axioms vls_full

end FiveSeedForest
