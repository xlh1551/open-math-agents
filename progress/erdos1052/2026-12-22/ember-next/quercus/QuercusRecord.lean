import QuercusRatio

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P X α β : ℤ} {S : ℕ → Finset ℕ}

theorem quercus_record {c : ℤ} (bad : PoppyBad e d)
    (H : GingerRecord e d (bayWidth d) h u g m q k)
    (words : ∀ b i : ℕ, (d-1)/2^i%2^b∈S b)
    (odd : A%2=1) (res : (A:ℤ)*e ≡ c [ZMOD 2^(Nat.log 2 e)])
    (rp : 16≤R) (ap : 5≤a) (rt : R<2^a) (large : 16*a+40≤Nat.log 2 e)
    (pr : A≤R) (kr : 2*k≤R) (qr : 4*(3*(A:ℤ)-c*k).natAbs<R) :
    Quercus S a (Nat.log 2 e) := by
  obtain ⟨X,P,xv,pa,op,oq,inv⟩ := marigold_signed H odd res
  let w := Nat.log 2 e/2
  let t := u-2*w
  have sc : u=t+2*w := by have := H.dist;unfold t w;omega
  exact quercus_ratio bad H words rp ap rt large xv rfl sc (marigold_tiny H kr rfl sc)
    oq op (by omega) qr inv

theorem quercus_length (rp : 16≤R) (time : a=Nat.log 2 R+1) :
    5≤a ∧ R<2^a ∧ 2^(a-1)≤R ∧ 2*a≤R := by
  have low := Nat.le_log_of_pow_le (by decide : 1<2) (show 2^4≤R from rp)
  have high := Nat.lt_pow_succ_log_self (by decide : 1<2) R
  have cap := Nat.pow_log_le_self 2 (by omega : R≠0)
  have sq := (valerian_growth low).trans cap
  refine ⟨by omega,by rwa [time],by simpa only [time,Nat.add_sub_cancel] using cap,?_⟩
  nlinarith

#print axioms quercus_record
#print axioms quercus_length

end FiveSeedForest
