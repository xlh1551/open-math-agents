import KalePrecision

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {P X T : ℤ} {a b : Bool}

theorem kale_join {D₁ D₂ D₃ t₁ t₂ t₃ : ℕ}
    (dp : 0<d) (ok : Ivy (d-1))
    (hp : 0<H) (lo : H≤N) (hi : N<2*H) (vp : 65536≤V) (vs : V≤B)
    (eq : V^2=8*B) (sm : 256*q<B)
    (ha : kaleSign a X=V) (hb : kaleSign b P=N) (link : T=P*((q:ℤ)+X)-1)
    (eq1 : D₁=2^t₁) (eq2 : D₂=2^t₂) (eq3 : D₃=2^t₃)
    (id1 : V*H^2=256*D₁) (id2 : B*H^3=256*D₂) (id3 : B*V*H^4=256*D₃)
    (md1 : (d:ℤ) ≡ kaleS1 P X [ZMOD (D₁:ℤ)*131072])
    (md2 : (d:ℤ) ≡ kaleS2 P X B T [ZMOD (D₂:ℤ)*131072])
    (md3 : (d:ℤ) ≡ kaleS3 P X B T [ZMOD (D₃:ℤ)*131072]) : False := by
  obtain ⟨n,nl,nu,low,high⟩ := kale_normalize lo hi
  obtain ⟨c1,c2,c3⟩ := kale_bounds nl nu
  have err1 := kale_first_error ha hb (kale_estimate_one hp hi vp id1)
  have err2 := kale_second_error (B:=B) hb link (kale_estimate_two hp hi (vp.trans vs) sm id2)
  have err3 := kale_third_error ha hb link (kale_estimate_total (hp.trans_le lo) (vp.trans vs) sm)
    (kale_estimate_three hp hi vp vs eq sm id3)
  apply kale_forbid (a:=a) (b:=b) nl nu
  · exact kale_block (E:=1) a dp ok eq1 (by decide : 0<2) low high id1 c1 err1 md1
  · exact kale_block (E:=5) b dp ok eq2 (by decide : 0<3) low high id2 c2 err2 md2
  exact kale_block (E:=17) a dp ok eq3 (by decide : 0<4) low high id3 c3 err3 md3

#print axioms kale_join

end FiveSeedForest
