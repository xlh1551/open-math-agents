import LindenCorner

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem linden_first (nine : 9≤q) (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (legal : Ivy (f-1)) (base : 2^r=1+q*t) (wide : q≤2^r)
    (rp : 0<r) (high : 2^264*r≤u) :
    ∃i k p : ℕ,0<k ∧ 0<p ∧ i+k+p<2^126 ∧ LindenCorner q u r t 0 i k p := by
  have room (i : ℕ) (lo : i<2^126) : r*i+0+263≤u := by
    have := Nat.mul_le_mul_right r lo.le
    rw [mul_comm r i]
    omega
  obtain ⟨i,k,p,kp,pp,le,ab,cd⟩ := ivy_four _ (lindenColor f u r 0)
    (by decide : 0<2^126) (fun i hi => linden_word eq legal (room i hi)) linden_words
  exact ⟨i,k,p,kp,pp,le,linden_corner nine eq base wide (by omega) (room _ le) ab cd⟩

theorem linden_second (nine : 9≤q) (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (legal : Ivy (f-1)) (base : 2^r=1+q*t) (wide : q≤2^r)
    (rp : 0<r) (high : 2^264*r≤u) (kl : k<2^126) (pl : p<2^126) (wl : w≤3*r) :
    ∃j A B : ℕ,2^126≤j ∧ 0<A*B ∧ A*B≤2^252 ∧
      r*j+w+263≤u ∧ LindenCorner q u r t w j (k*B) (p*A) := by
  let I := fun i j => 2^126+k*j+p*i
  have room (i j : ℕ) (il : i<2^126) (jl : j<2^126) : r*I i j+w+263≤u := by
    have g := Nat.mul_le_mul kl.le jl.le
    have h := Nat.mul_le_mul pl.le il.le
    have le : I i j≤2^254 := by unfold I;omega
    have := Nat.mul_le_mul_right r le
    rw [mul_comm r]
    omega
  obtain ⟨i,j,A,B,ap,bp,ai,bj,ab,cd⟩ := linden_grid _
    (fun i j => lindenColor f u r w (I i j)) (by decide : 0<2^126)
    (fun i j il jl => linden_word eq legal (room _ _ il jl)) linden_words
  have off1 : I i (j+B)=I i j+k*B := by unfold I;ring
  have off2 : I (i+A) j=I i j+p*A := by unfold I;ring
  have off3 : I (i+A) (j+B)=I i j+k*B+p*A := by unfold I;ring
  have last := room _ _ ai bj
  rw [off1] at ab
  rw [off2,off3] at cd
  rw [off3] at last
  refine ⟨I i j,A,B,by unfold I;omega,Nat.mul_pos ap bp,?_,room i j (by omega) (by omega),
    linden_corner nine eq base wide (by omega) last ab cd⟩
  rw [show (2:ℕ)^252=2^126*2^126 by decide]
  exact Nat.mul_le_mul (by omega : A≤2^126) (by omega : B≤2^126)

#print axioms linden_first
#print axioms linden_second

end FiveSeedForest
