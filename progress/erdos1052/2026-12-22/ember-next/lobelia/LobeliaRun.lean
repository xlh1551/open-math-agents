import LobeliaInitial

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem lb_run {x : ℤ} (H : RoseState u q j x (-1))
    (xp : 0<x) (cap : q<2^k) (strong : 4*2^u<q^2) (lx : x.natAbs<2^b)
    (ou : Odd u) (nv : n*u≤j)
    (xx : x ≡ kaX (j%4) (u%4) 0 [ZMOD 15])
    (yy : (-1:ℤ) ≡ kaY (j%4) (u%4) 0 [ZMOD 15])
    (qq : q ≡ kaQ (j%4) (u%4) [MOD 15]) :
    ∃ X Y : ℤ, RoseState u q (j-n*u) X Y ∧ X.natAbs*2^(n*u)<2^(b+n*k) ∧
      0<X ∧ -1≤Y ∧ 2*Y≤(q:ℤ)*X ∧
      X ≡ kaX (j%4) (u%4) (n%24) [ZMOD 15] ∧ Y ≡ kaY (j%4) (u%4) (n%24) [ZMOD 15] := by
  induction n with
  | zero =>
    refine ⟨x,-1,by simpa using H,by simpa using lx,xp,le_rfl,?_,xx,yy⟩
    have : 0≤(q:ℤ)*x := by positivity
    omega
  | succ n ih =>
    rw [Nat.succ_mul] at nv
    obtain ⟨X,Y,S,ls,xpos,ypos,cone,xc,yc⟩ := ih (by omega)
    have ur : u≤j-n*u := by omega
    have dv := rose_div S
    rw [min_eq_right ur] at dv
    obtain ⟨Z,id⟩ := dv
    obtain ⟨zp,zc,sz⟩ := gardenia_step xpos ypos cone cap strong le_rfl id ls
    rw [Nat.succ_mul,Nat.succ_mul,show j-(n*u+u)=j-n*u-u by omega,←add_assoc b]
    refine ⟨Z,X,rose_step S ou.pos ur id,sz,zp,by omega,zc,?_⟩
    have row := ka_step _ (Nat.mod_lt j (by decide)) _ (Nat.mod_lt u (by decide))
      (by have := Nat.odd_iff.mp ou;omega) _ (Nat.mod_lt n (by decide))
    rw [show n.succ%24=(n%24+1)%24 by omega,row.2.2.1,row.2.2.2]
    exact ⟨ka_transition ou id qq xc yc,xc⟩

#print axioms lb_run

end FiveSeedForest
