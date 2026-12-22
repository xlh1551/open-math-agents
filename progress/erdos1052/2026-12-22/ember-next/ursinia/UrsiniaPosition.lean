import UrsiniaDeficit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ursinia_position (bad : PoppyBad e d) (H : Sweetpea e d j (bayHeight d) u g m q)
    (T : Tamarisk d j u q w A n X v L Y)
    (lo : u<2*w) (ap : 0<A) (size : A≤2^p) (cap : 4*p+g≤u) :
    16*q<9*2^m ∧ 2*(2^j-d)<3*2^(j-bayHeight d) ∧
    ∃ k, 7≤k ∧ k≤p ∧ A≤2^k ∧ 121*2^k<128*A ∧ k%2=0 ∧
      4*k+g+6≤u ∧ (u-(m+2*k-1))%4=0 := by
  obtain ⟨k,high,kp,up,top⟩ := ursinia_prefix bad H T lo ap size cap
  have sc := H.scale
  have grade := H.grade
  have gp := H.gap
  have sp := H.lower.split
  have phase := tamarisk_phase H T
  have ou := Nat.odd_iff.mp H.odd
  have oh : bayHeight d%2=1 := by
    obtain ⟨n,S,D,free,_,_⟩ := bad
    exact Nat.odd_iff.mp (camellia_leaf D free).2.2
  have lower := ginger_low H.lower (m:=m) (by omega) (by omega)
  have qlo : 2^m<4*q := by
    have eq : 2^m=2^(m-2)*4 := by
      rw [show (4:ℕ)=2^2 by decide,←pow_add,Nat.sub_add_cancel (by omega)]
    omega
  have room : 1024≤2^m*2^k := by
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide : 0<2) (show 10≤m+k by omega)
  obtain ⟨sm,big,cut⟩ := ursinia_size qlo H.upper top up T.pay room
  have eq : 2^m*(2^k)^2=2^(m+2*k) := by rw [←pow_mul,←pow_add,mul_comm k 2]
  rw [eq] at sm big cut
  obtain ⟨lt,mod4,dist⟩ := ursinia_band H.legal (by have := H.lower.big;omega)
    T.sum T.oy H.odd (by omega : (m+2*k)%2=0) (by omega) (by omega) sm big
  exact ⟨cut lt,ursinia_deficit H (cut lt),k,high,kp,up,top,by omega,by omega,mod4⟩

#print axioms ursinia_position

end FiveSeedForest
