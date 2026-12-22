import ZantedeschiaWindow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {S : Finset ℕ}

def ztCut (R : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => 7*ztScale R i

theorem zt_cut (fit : 7*M≤4^d) : M*ztCut R (k+1-d) ≤ ztScale R k := by
  by_cases le : d≤k
  · rw [show k+1-d=(k-d)+1 by omega,ztCut,
      show ztScale R k=4^d*ztScale R (k-d) by
        unfold ztScale
        nth_rw 1 [show k=d+(k-d) by omega]
        rw [pow_add]
        ring]
    calc
      _ = 7*M*ztScale R (k-d) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ fit
  rw [show k+1-d=0 by omega,ztCut,mul_zero]
  omega

theorem zt_at (pos : 0<R) (mid : YaMiddle L R S) (need : YaLocal L R S)
    (scale : G=ztScale R k) (stop : 7*G≤L) (wide : 2*V≤G)
    (full : (ztWindow S (max U V) G).card<M) (slot : M*U≤G) (mp : 0<M) :
    k+2≤(ztWindow S U G).card+(ztWindow S V G).card := by
  have room : R≤G := by rw [scale];simpa [ztScale] using zt_mono R (Nat.zero_le k)
  obtain ⟨H,hh,gh,hi,pre⟩ := zt_gap mid room stop (by omega : V≤G) full slot
  have lim := Nat.mul_le_mul_right U (show 1≤M from mp)
  rw [one_mul] at lim
  exact zt_window pos need hh (by omega) wide gh hi stop pre scale

theorem zt_shell (pos : 0<R) (mid : YaMiddle L R S) (need : YaLocal L R S)
    (stop : 7*ztScale R k≤L) (fit : 7*((k+3)/2)≤4^d ∨ 7*(S.card+1)≤4^d) :
    k+2≤(ztWindow S (ztCut R (k+1-d)) (ztScale R k)).card+
      (ztWindow S (ztCut R (k+1-2)) (ztScale R k)).card := by
  let U := ztCut R (k+1-d)
  let V := ztCut R (k+1-2)
  let G := ztScale R k
  let B := ztWindow S (max U V) G
  have wide : 2*V≤G := zt_cut (by decide : 7*2≤4^2)
  rcases fit with test|total
  · by_cases len : B.card<(k+3)/2
    · exact zt_at pos mid need rfl stop wide len (zt_cut test) (by omega)
    have left : B⊆ztWindow S U G := by
      intro i hi
      obtain ⟨a,b,h⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨a,le_trans (le_max_left _ _) b,h⟩
    have right : B⊆ztWindow S V G := by
      intro i hi
      obtain ⟨a,b,h⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨a,le_trans (le_max_right _ _) b,h⟩
    have := card_le_card left
    have := card_le_card right
    change k+2≤(ztWindow S U G).card+(ztWindow S V G).card
    omega
  have len : B.card<S.card+1 := Nat.lt_succ_of_le (card_le_card (filter_subset _ _))
  exact zt_at pos mid need rfl stop wide len (zt_cut total) (by omega)

#print axioms zt_cut
#print axioms zt_at
#print axioms zt_shell

end FiveSeedForest
