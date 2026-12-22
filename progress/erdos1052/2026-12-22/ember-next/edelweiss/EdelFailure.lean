import EdelSides

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem edel_failure (size : 32≤M) (lo : 100*M<e) (hi : e≤200*M)
    (away : e∉edelBand M t) (room : 2*t≤M) (wide : 3*Nat.log 2 M≤t) (F : NettleForest) (prime : ∀x∈F.nodes,Nat.Prime x)
    (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p) (odd : Odd e) (dvd : F.value∣2^e+1)
    (bad : e+15<4*F.cost m+Nat.log 2 e) :
    (∀p∈F.leaves,p=m) ∧
    ∃u q,PeonyLower e F.value F.width (F.cost m) u q ∧ 2*q≤2^u ∧
      2*t+4≤u+Nat.log 2 M ∧ 2^t≤q ∧
      4*F.cost m+2*t≤e+u+4 ∧
      u^2<(2*e-u)*(Nat.log 2 e-10) ∧
      YarrowRange e F.width (F.cost m) u (Nat.log 2 e) := by
  have res := nettle_value_three F
  have three : 3∣2^e+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1
  have proper : F.value<2^e+1 := by
    have := Nat.le_of_dvd (Nat.succ_pos _) dvd
    omega
  obtain ⟨single,mem,_,_,_⟩ := camellia_odd F mm least odd dvd proper bad
  have big := nettle_value_large F mm least
  have path := edel_path F prime mm single big odd dvd
  have out : e∉laurelBand M (dahliaExtra M (Nat.log 2 M)) := fun hit => away (mem_union_right _ hit)
  have legal := wattle_path F prime mm single big odd dvd
  have oe := Nat.odd_iff.mp odd
  have narrow : 2*F.width<e := by
    by_contra! high
    obtain ⟨f,a,q,H⟩ := nettle_index F mm least dvd proper (by omega)
    have div : 3∣f := by
      rw [←H.df] at three
      exact (Nat.prime_three.dvd_mul.mp three).resolve_left (by omega)
    have path := (nettle_path F mm single big).2
    have highq := nettle_bound F path mem H.ex H.lt div (by have := H.oq;omega) H.small
    exact edel_upper H legal size lo hi out highq bad
  obtain ⟨u,split⟩ := Nat.exists_eq_add_of_le narrow.le
  obtain ⟨q,H⟩ := peony_lower F mm least dvd split
  have low := edel_lower H legal (Nat.odd_iff.mpr (nettle_odd F mem)) size lo hi out (by omega) bad
  have cap := violet_cap H (nettle_seven F mm least mem) (sage_single F mm least single)
  obtain ⟨qlo,gain,bottom⟩ := edel_gap H lo hi away room odd path low cap (by omega) bad
  have bd := ulex_bound F mm least (Or.inl odd) dvd
  rw [show elmDistance e (2*F.width)=u by unfold elmDistance;omega] at bd
  have gap : u^2<(2*e-u)*(Nat.log 2 e-10) := bd.trans_le (Nat.mul_le_mul_left _ (by omega))
  have se := Nat.pow_log_le_self 2 (by omega : e≠0)
  obtain ⟨log,large,small⟩ := xyris_narrow gap se
  have ht : 4*F.cost m≤e+6 := by
    by_contra! no
    rw [show e+6-4*F.cost m=0 by omega,mul_zero] at bd
    omega
  have five := Nat.le_log_of_pow_le (by decide : 1<2) (show 2^5≤M from size)
  exact ⟨single,u,q,H,low,by omega,qlo,gain,gap,
    ⟨split,H.ha,bad,by omega,small,large,(xyris_scale log).trans se,log,ht⟩⟩

#print axioms edel_failure

end FiveSeedForest
