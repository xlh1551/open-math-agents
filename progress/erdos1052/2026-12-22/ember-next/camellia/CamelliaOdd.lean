import CamelliaUpper

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem camellia_odd (F : NettleForest) (mm : m∈F.nodes)
    (least : ∀p∈F.nodes,m≤p) (odd : Odd e) (dv : F.value∣2^e+1)
    (proper : F.value<2^e+1) (bad : e+15<4*F.cost m+Nat.log 2 e) :
    (∀p∈F.leaves,p=m) ∧ F.value∈F.nodes ∧ 4*e<9*F.nodes.card^2 ∧
      2048≤e ∧ 32*elmDistance e (2*F.width)<e := by
  have parity := Nat.odd_iff.mp odd
  have se := Nat.pow_log_le_self 2 (show e≠0 by omega)
  have single : ∀p∈F.leaves,p=m := by
    intro p pm
    by_contra ne
    rcases le_or_gt (2*F.width) e with narrow|wide
    · have := (peony_multiple F mm least dv narrow pm ne).2
      have := nettle_log (Nat.log 2 e)
      omega
    have := nettle_log_multi (nettle_multiple_height F mm least dv proper wide pm ne) se
    omega
  have mem := (nettle_path F mm single (nettle_value_large F mm least)).1
  have near := sage_single F mm least single
  have bits := xyris_deficit F mm least single
  have first := ulex_bound F mm least (Or.inl odd) dv
  have gap := first.trans_le (Nat.mul_le_mul_left _ (show e+6-4*F.cost m≤Nat.log 2 e-10 by omega))
  obtain ⟨_,large,small⟩ := xyris_narrow gap se
  refine ⟨single,mem,camellia_size gap se ?_ bad,large,small⟩
  rcases le_or_gt (2*F.width) e with narrow|wide
  · obtain ⟨q,H⟩ := peony_lower F mm least dv (show e=2*F.width+(e-2*F.width) by omega)
    have := xyris_gain H bits (nettle_seven F mm least mem) near
    unfold elmDistance
    omega
  obtain ⟨f,a,q,H⟩ := nettle_index F mm least dv proper wide
  have ht : 3*F.cost m≤e := by
    by_contra! no
    rw [show e+6-4*F.cost m=0 by omega,mul_zero] at first
    omega
  have := camellia_upper_gain H near bits ht
  unfold elmDistance
  omega

#print axioms camellia_odd

end FiveSeedForest
