import TradescantiaPrimes

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem umb_high (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (hl : l=bayHeight d%60) (deep : k≤m) (pr : p.Prime) (oddp : p≠2)
    (small : 8*p≤e) (cycle : 2^60 ≡ 1 [MOD p]) :
    jsnTop d (bayWidth d) (bayHeight d) k%p≠2^(l+k)%p := by
  have width := (nym_data bad H).2.1
  have hj := H.main.hc
  have eq := H.band.sum
  generalize hx : 2^bayWidth d-d=D at eq
  rw [show bayWidth d=bayHeight d+k+(bayWidth d-bayHeight d-k) by omega,pow_add] at eq
  have fl := endive_floor H.band.pos eq (by positivity)
  unfold jsnTop
  rw [hx]
  intro hit
  have aux : D/2^(bayWidth d-bayHeight d-k) ≡ 2^(bayHeight d+k) [MOD p] := by
    have md := (nym_reduce cycle hl).mul_right (2^k)
    rw [←pow_add,←pow_add] at md
    exact (show _ ≡ 2^(l+k) [MOD p] from hit).trans md.symm
  rw [←fl,show ∀ x y : ℕ, x+(y+1)=(x+1)+y by intros;omega] at aux
  exact saffron_avoid bad pr oddp (ulmus_small bad small) _ (Nat.add_modEq_right_iff.mp aux.symm)

theorem umb_low_eq (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 25≤t) (hl : l=bayHeight d%60) (em : E=e%60)
    (deep : k≤m) (off : k+1=t+i) (dv : p∣d-1) (cycle : 2^60 ≡ 1 [MOD p]) :
    pavY d m k+2^i*(2^E+1) ≡ 2^i*2^(t-2+2*l)+jsnBottom q m k [MOD p] := by
  have ux := H.ux
  have offset := H.offset
  have sc := H.scale
  have grade := H.grade
  have sp := H.main.split
  have lt := H.main.lt
  have big := H.main.big
  have xp : x+1=t-2+2*bayHeight d := by omega
  have dc := dv.zero_modEq_nat.add_right 1
  rw [zero_add,Nat.sub_add_cancel (by omega : 1≤d)] at dc
  have fc := dc.mul_right f
  rw [one_mul,H.main.df] at fc
  have fm := fc.trans ((nym_reduce cycle em).add_right 1)
  have shift := nerine_shift H.main (show bayWidth d-x=m-k+i by omega)
  have ht := ((nym_reduce cycle hl).pow 2).mul_left (2^(t-2))
  rw [←pow_mul,←pow_mul,mul_comm (bayHeight d) 2,mul_comm l 2,←pow_add,←pow_add,←xp] at ht
  have eq := (fm.symm.mul_left (2^i)).add_left ((d-1)/2^(m-k))
  rw [shift] at eq
  exact eq.trans ((ht.mul_left (2^i)).add_right ((q-1)/2^(m-k)))

#print axioms umb_high
#print axioms umb_low_eq

end FiveSeedForest
