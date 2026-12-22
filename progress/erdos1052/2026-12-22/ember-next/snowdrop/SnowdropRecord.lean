import SnowdropRatio

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P X α β : ℤ} {S : ℕ → Finset ℕ}

theorem snowdrop_record {c : ℤ} (bad : PoppyBad e d)
    (H : GingerRecord e d (bayWidth d) h u g m q k)
    (words : ∀ b i : ℕ, (d-1)/2^i%2^b∈S b)
    (charge : ∀ m, 33^m*(S m).card≤2^23*40^m)
    (odd : A%2=1) (res : (A:ℤ)*e ≡ c [ZMOD 2^(Nat.log 2 e)])
    (rp : 16≤R) (ap : 5≤a) (rt : R<2^a) (large : 16*a+40≤Nat.log 2 e)
    (pr : A≤R) (kr : 2*k≤R) (qr : 4*(3*(A:ℤ)-c*k).natAbs<R) :
    33^a*Nat.log 2 e≤(484*2^23)*40^a := by
  obtain ⟨X,P,xv,pa,op,oq,inv⟩ := marigold_signed H odd res
  let w := Nat.log 2 e/2
  let t := u-2*w
  have sc : u=t+2*w := by have := H.dist;unfold t w;omega
  exact snowdrop_ratio bad H words charge rp ap rt large xv rfl sc (marigold_tiny H kr rfl sc)
    oq op (by omega) qr inv

#print axioms snowdrop_record

end FiveSeedForest
