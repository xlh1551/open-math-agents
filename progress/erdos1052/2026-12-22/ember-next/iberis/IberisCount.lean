import IberisBox

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ib_cover (B : ℕ) (log : t=Nat.log 2 N) (size : M=Nat.sqrt (2*N*t)) :
    ibSet N B ⊆ range (4*B) ∪ (ibBox M t B).image (ibDecode B) := by
  intro e he
  obtain ⟨lt,d,bad,limit⟩ := mem_filter.mp he
  have le : e≤N := Nat.le_of_lt_succ (mem_range.mp lt)
  let g := e+4-4*bayHeight d
  let u := elmDistance e (2*bayWidth d)
  obtain ⟨gp,low,up,slack,cap,_⟩ := hb_data bad (rfl : u=_) (rfl : g=_)
  have top : g≤t := by rw [log];exact (low.trans (Nat.sub_le _ _)).trans (Nat.log_mono_right le)
  by_cases small : u≤2*g
  · exact mem_union_left _ (mem_range.mpr (ib_small gp slack limit small))
  have width : u≤M := by
    rw [size]
    exact ib_sqrt (cap.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 le) top))
  obtain ⟨_,k,_,close⟩ := hb_width bad (rfl : u=_) (rfl : g=_) (by omega)
  obtain ⟨a,b,al,bl,alpha,beta⟩ := ib_code gp (by omega) slack limit close
  exact mem_union_right _ (ib_encode up width gp top al bl alpha beta)

theorem ib_count (N B : ℕ) :
    let t := Nat.log 2 N
    (ibSet N B).card≤4*B+8*B^2*t*Nat.sqrt (2*N*t) := by
  intro t
  apply (card_le_card (ib_cover (N:=N) B rfl rfl)).trans
  apply (card_union_le _ _).trans
  rw [card_range]
  apply Nat.add_le_add_left
  apply card_image_le.trans
  simp only [ibBox,card_product,card_range,t]
  exact le_of_eq (by ring)

#print axioms ib_cover
#print axioms ib_count

end FiveSeedForest
