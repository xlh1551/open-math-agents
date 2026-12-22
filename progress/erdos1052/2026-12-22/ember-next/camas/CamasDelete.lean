import CamasSplit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {S : Finset ℕ} {D q C W c₀ : ℤ} {f : ℕ → ℤ}

theorem cm_delete (base : CrocusBase j l c L D q c₀)
    (time : 4*R≤T) (high : 3*T≤H) (room : H+3*T≤L) (pos : a+H+T=L)
    (budget : c+2*s+2*p+8≤R)
    (wp : 1≤W) (wb : |W|≤2^p) (start : |C|≤2^p)
    (few : S.card < 2^(s+1)) (size : ∀ i ∈ S, |f i|≤2^p)
    (nz : WwNonzero S (wwValue f)) (mark : a+T ∈ S)
    (rep : (2:ℤ)^L ∣ W*D-(C+∑ i ∈ S, wwValue f i))
    (gap : ∀ i ∈ S, i≤a → i≤a-2*T)
    (pair : ∀ i ∈ cmHigh S a T, ∀ j ∈ cmHigh S a T, i+j≤a+L-2*T ∨ a+L≤ i+j) :
    False := by
  let U := C+∑ i ∈ cmLow S a, wwValue f i
  let V := ∑ i ∈ cmHigh S a T, wwValue f i
  let B := ∑ i ∈ cmMid S a T, wwValue f i
  have ux := cm_low few size start gap
  obtain ⟨ne,dv,bx⟩ := cm_mid few size nz mark (by omega)
  have sub : cmHigh S a T ⊆ S := filter_subset _ _
  obtain ⟨N,nx,cut⟩ := cm_pairs ((card_le_card sub).trans_lt few)
    (fun i hi => size i (sub hi)) pair
  have vd : (2:ℤ)^a ∣ V := by
    apply cm_dvd
    intro i hi
    have h : a+T< i := (mem_filter.mp hi).2
    omega
  have diff : (2:ℤ)^L ∣ W*D-B-(U+V) := by
    rw [cm_split S a T] at rep
    unfold U V B
    convert rep using 1
    ring
  have tiny := cm_small base rfl (by omega : 2*T≤a) (by omega) budget wb bx ux nx
  have residue := cm_residue rfl (by omega : a≤L) vd diff cut l W q c₀
  exact bm_taylor base (by omega) time room high pos rfl wp wb ne dv bx budget tiny residue

#print axioms cm_delete

end FiveSeedForest
