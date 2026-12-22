import QuercusScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P X α β : ℤ} {S : ℕ → Finset ℕ}

def Quercus (S : ℕ → Finset ℕ) (a s : ℕ) : Prop :=
  ∃ l m : ℕ, 0<l ∧ l≤(S (a-2)).card ∧ m≤2*(a-2)+2+Nat.log 2 l ∧
    s≤l*(34*a+2*(S m).card)

theorem quercus_short (words : ∀ m i : ℕ, (d-1)/2^i%2^m∈S m)
    (large : 5≤a) (time : w=s/2) (short : w<a+(S (a-2)).card+(a-2)) :
    Quercus S a s := by
  have pos := Finset.card_pos.mpr (show (S (a-2)).Nonempty from ⟨_,words (a-2) 0⟩)
  exact ⟨1,a-2,by decide,pos,by omega,by rw [one_mul];omega⟩

theorem quercus_windows (bad : PoppyBad e d) (legal : Ivy (d-1))
    (words : ∀ m i : ℕ, (d-1)/2^i%2^m∈S m)
    (odd : Odd Q) (op : Odd P) (pp : p.Prime) (pq : p∣Q) (pn : ¬(p:ℤ)∣P)
    (cop : Q.Coprime P.natAbs) (rp : 16≤R) (qr : 4*Q<R) (pr : P.natAbs≤R)
    (ha : α.natAbs≤R^2) (hb : (β*Q).natAbs≤R^4) (hc : (P^2*2^t).natAbs≤R^4)
    (eq : P*q=(Q:ℤ)+α*2^w+β*(2^w)^2)
    (main : (q:ℤ)*d ≡ 1+2^t*(2^w)^2*(d:ℤ)^2 [ZMOD (2:ℤ)^j])
    (inv : (Q:ℤ)*d ≡ P [ZMOD 2^w]) (large : 5≤a) (rt : R<2^a) (time : w=s/2)
    (room : 2*Q*w≤j) : Quercus S a s := by
  have qs := quercus_scale large qr rt
  by_cases enough : a+(S (a-2)).card+(a-2)≤w
  · have big := pp.one_lt.trans_le (Nat.le_of_dvd odd.pos pq)
    obtain ⟨l,lp,base,lq,ls⟩ := primrose_initial odd big (quill_facts bad).1.pos cop inv
      (pr.trans_lt rt) qs.le (words (a-2)) enough
    have fit := (Nat.mul_le_mul_right w (Nat.mul_le_mul_left 2 lq)).trans room
    obtain ⟨n,D,G,T,ξ,_,nt,_,div,H,co,sz,md⟩ := osmanthus_expansion odd op pp pq pn
      (by omega : 4≤R) (by omega) pr ha hb hc eq main lp base lq fit rt
    obtain ⟨tm,ma⟩ := quercus_log large qs lp lq nt div
    have win := primrose_limit bad legal H co md sz tm (words _)
    exact ⟨l,_,lp,ls,le_rfl,quercus_charge large lp nt ma time win⟩
  exact quercus_short words large time (lt_of_not_ge enough)

#print axioms quercus_short
#print axioms quercus_windows

end FiveSeedForest
