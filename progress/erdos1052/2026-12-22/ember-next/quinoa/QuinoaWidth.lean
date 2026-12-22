import QuinoaGrowth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem quinoa_gain (bad : PoppyBad e d) (ep : e.Prime) (pos : 0<t) (size : t≤2*w)
    (wv : w≤(e-2*bayWidth d+3)/2) (low : e%2^w≤2^L) :
    5*Nat.log 2 e+18*Nat.log 2 t≤5*(e-2*bayWidth d+L)+455 := by
  have bound := quinoa_prime bad ep (by omega : 1≤w) wv low
  have step := quinoa_log bound pos size
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  obtain ⟨_,_,_,H⟩ := ginger_data D free ep fail
  have := H.dist
  omega

theorem quinoa_half (bad : PoppyBad e d) (ep : e.Prime)
    (low : e%2^((Nat.log 2 e+1)/2)≤2^L) :
    let s := Nat.log 2 e
    5*s+18*Nat.log 2 s≤5*(e-2*bayWidth d+L)+455 := by
  have big := (quill_facts bad).2.2.1
  have log : 16≤Nat.log 2 e := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr big
  have far : Nat.log 2 e+3≤e-2*bayWidth d := by
    obtain ⟨n,S,D,free,rfl,fail⟩ := bad
    obtain ⟨_,_,_,H⟩ := ginger_data D free ep fail
    exact H.dist
  exact quinoa_gain (t:=Nat.log 2 e) (w:=(Nat.log 2 e+1)/2) bad ep (by omega) (by omega) (by omega) low

theorem quinoa_offset (bad : PoppyBad e d) (ep : e.Prime)
    (near : e≤2^(Nat.log 2 e)+2^L) :
    let s := Nat.log 2 e
    5*s+18*Nat.log 2 s≤5*(e-2*bayWidth d+L)+455 := by
  have div := pow_dvd_pow 2 (by omega : (Nat.log 2 e+1)/2≤Nat.log 2 e)
  have base := Nat.pow_log_le_self 2 ep.ne_zero
  apply quinoa_half bad ep
  have md : e ≡ e-2^(Nat.log 2 e) [MOD 2^((Nat.log 2 e+1)/2)] := by
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (Nat.sub_le _ _)).mpr
    rwa [Nat.sub_sub_self base]
  unfold Nat.ModEq at md
  rw [md]
  exact (Nat.mod_le _ _).trans (by omega)

#print axioms quinoa_gain
#print axioms quinoa_half
#print axioms quinoa_offset

end FiveSeedForest
