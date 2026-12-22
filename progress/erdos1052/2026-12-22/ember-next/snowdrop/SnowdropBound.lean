import SnowdropRecord

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P X α β : ℤ} {S : ℕ → Finset ℕ}

attribute [local irreducible] quillSamples quillAll in
theorem snowdrop_rate {c : ℤ} (bad : PoppyBad e d)
    (H : GingerRecord e d (bayWidth d) h u g m q k)
    (odd : A%2=1) (res : (A:ℤ)*e ≡ c [ZMOD 2^(Nat.log 2 e)])
    (rp : 16≤R) (pr : A≤R) (kr : 2*k≤R) (qr : 4*(3*(A:ℤ)-c*k).natAbs<R) :
    18*Nat.log 2 (Nat.log 2 e)≤574+5*(Nat.log 2 R+1) := by
  let a := Nat.log 2 R+1
  let s := Nat.log 2 e
  obtain ⟨ap,rt,_,_⟩ := quercus_length (a:=a) rp rfl
  by_contra! fail
  change 574+5*a<18*Nat.log 2 s at fail
  have sq := valerian_growth (by omega : 4≤Nat.log 2 s)
  have sp : 0<s := by
    by_contra! no
    rw [show s=0 by omega,Nat.log_zero_right] at fail
    omega
  have lg := sq.trans (Nat.pow_log_le_self 2 sp.ne')
  have large : 16*a+40≤s := by
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (show 33≤Nat.log 2 s by omega)
    rw [hz] at fail lg
    nlinarith only [fail,lg]
  have words := quill_sample (quinoa_path bad)
  have out := snowdrop_record (S:=quillSamples) bad H words quill_samples odd res rp ap rt large pr kr qr
  exact fail.not_ge (quercus_weight (B:=574) out sp (by decide +kernel))

#print axioms snowdrop_rate

end FiveSeedForest
