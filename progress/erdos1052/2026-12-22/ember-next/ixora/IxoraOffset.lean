import IxoraGain

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {r : ℤ}

theorem ixora_offset (bad : PoppyBad e d) (half : (2:ℤ)^(e/2) ≡ r [ZMOD e])
    (sm : |r|≤180) (near : e≤2^(Nat.log 2 e)+2^L) :
    let s := Nat.log 2 e
    5*s+18*Nat.log 2 s≤5*(e-2*bayWidth d+L)+455 := by
  have pos := (quill_facts bad).2.2.1
  have div := pow_dvd_pow 2 (by omega : (Nat.log 2 e+1)/2≤Nat.log 2 e)
  have base := Nat.pow_log_le_self 2 (by omega : e≠0)
  have md : e ≡ e-2^(Nat.log 2 e) [MOD 2^((Nat.log 2 e+1)/2)] := by
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (Nat.sub_le _ _)).mpr
    rwa [Nat.sub_sub_self base]
  exact ixora_gain bad half sm md (by omega)

theorem ixora_eventually (L b : ℕ) :
    ∃ s₀ : ℕ, ∀ e d : ℕ, ∀ r : ℤ, PoppyBad e d →
      (2:ℤ)^(e/2) ≡ r [ZMOD e] → |r|≤180 → e%2^((Nat.log 2 e+1)/2)≤2^L →
      s₀≤Nat.log 2 e → 2*bayWidth d+Nat.log 2 e+b≤e := by
  refine ⟨2^((5*(b+L)+472)/18),?_⟩
  intro e d r bad half sm low high
  have gain := ixora_suffix bad half sm low
  dsimp only at gain
  have step := Nat.le_log_of_pow_le (by decide : 1<2) high
  have gap := (freesia_failure bad half sm).1
  omega

#print axioms ixora_offset
#print axioms ixora_eventually

end FiveSeedForest
