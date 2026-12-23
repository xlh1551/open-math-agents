import RuelliaTwo

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem rll_long {C S : ℕ → ℕ} (h : Rll C S l) (jl : j≤l)
    (form : C j+A+2=2^j) (size : D+2*A=2^j) (sq : A^2=2^j*H)
    (big : 32*A≤2^j) (pos : 0<A) (md : D%15=0) (hp : H%15=1) : False := by
  have up : (A+1)^2<2^j*(H+1) := by nlinarith only [big,pos,sq]
  have band := rll_two form size sq.ge up (rll_weak (h.lo j jl)) (h.hi j jl)
  have sp := h.sums j jl
  unfold rllSum at sp
  have eq : S j+2=D+H := by omega
  have more : j+1≤l := by
    by_contra! stop
    have last := h.last.2
    rw [show l=j by omega] at last
    simp only [endiveDigit,Bool.or_eq_true,beq_iff_eq] at last
    omega
  obtain ⟨bits,grow⟩ := h.step j more
  have hi := h.hi (j+1) more
  rw [pow_succ'] at hi
  have ub := rll_after form size sq big pos (by omega) hi
  have next := h.sums (j+1) more
  unfold rllSum at next
  omega

theorem rll_second {C S : ℕ → ℕ} (h : Rll C S l) (il : i+1≤l)
    (r5 : 5≤r) (ri : r ≤ i) (rp : r%4=1)
    (eq : C i+2^(i-r)+1=2^i) (zero : C (i+1)=2*C i) : False := by
  have ii : i≤l := by omega
  have z := (pav_double (h.digits i ii) (h.digits _ il) zero).1
  obtain ⟨pos,big,md,_⟩ := rll_ratio r5 ri rp rfl rfl
  have ip : i%4=1 := by
    have p := rll_pow i
    have q := rll_pow (i-r)
    omega
  let D := 2^i-2*2^(i-r)
  have ds : D+2*2^(i-r)=2^i := by unfold D;omega
  have dp : D%15=0 := by omega
  have form : C (i+1)+2^(i+1-r)+2=2^(i+1) := by
    rw [show i+1-r=i-r+1 by omega,pow_succ' 2 (i-r),pow_succ' 2 i]
    omega
  have size : 2*D+2*2^(i+1-r)=2^(i+1) := by
    rw [show i+1-r=i-r+1 by omega,pow_succ' 2 (i-r),pow_succ' 2 i]
    omega
  obtain ⟨pos',big',_,sh|⟨jr,sq⟩⟩ := rll_ratio r5 (by omega : r ≤ i+1) rp rfl rfl
  · have old := rll_parent eq ds (rll_weak (h.lo i ii))
    exact rll_short form size sh big' pos' (h.hi _ il) (by omega : 2*D≤2*S i+6)
      (h.step i il).2 (by omega) (h.sums i ii) (h.sums _ il)
  · have hp := rll_pow (i+1-2*r)
    exact rll_long h il form size sq big' pos' (by omega) (by omega)

#print axioms rll_long
#print axioms rll_second

end FiveSeedForest
