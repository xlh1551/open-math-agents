import WoodruffFactor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem woodruff_outside (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (odd : Odd e) (dvd : F.value∣2^e+1)
    (adm : WoodruffAdmissible F e e.minFac) (kp : 2≤k)
    (le : e≤N) (out : e∉vervainSet N k) :
    e^(k-1)<(e+4-4*F.cost m)^k := by
  have gt : 1<e := by
    have := fern_forest F mm least odd dvd
    have := (nettle_interval F mm least rfl rfl rfl).1
    omega
  have hp := Nat.minFac_prime (show e≠1 by omega)
  by_contra! small
  have step := woodruff_factor F mm least odd dvd hp.one_lt (Nat.minFac_dvd e) adm
    (le_max_left 256 e.minFac) (le_max_right _ _)
  exact out (mem_filter.mpr ⟨mem_Icc.mpr ⟨gt.le,le⟩,gt,vervain_power kp step small⟩)


theorem woodruff_global (N : ℕ) (kp : 2≤k) :
    ∃ E : Finset ℕ, E⊆Icc 1 N ∧ Nat.log 2 N*E.card≤(1+8*k*2^(8*k))*N ∧
      ∀ {e m : ℕ} (F : NettleForest), m∈F.nodes → (∀p∈F.nodes,m≤p) →
        Odd e → F.value∣2^e+1 → WoodruffAdmissible F e e.minFac →
        e≤N → e∉E → e^(k-1)<(e+4-4*F.cost m)^k := by
  refine ⟨vervainSet N k,filter_subset _ _,vervain_count N kp,?_⟩
  intro e m F mm least odd dvd adm
  exact woodruff_outside F mm least odd dvd adm kp

#print axioms woodruff_outside
#print axioms woodruff_global

end FiveSeedForest
