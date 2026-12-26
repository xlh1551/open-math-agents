import UmbellulariaPath

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem umb_parts (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 25≤t) (head : jsnTop d (bayWidth d) (bayHeight d) (t-2)=2^(t-2))
    (deep : t+i≤m) (room : i+4≤t)
    (top : jsnTop d (bayWidth d) (bayHeight d) (t+i-1)=2^(t+i-1)+r) :
    pavC d (t+i-1)+(r+1)=2^(t+i-1) ∧ jsnBottom q m (t+i)=2^(t-2+i)+r := by
  have line := spn_persist bad H head tp (by omega) (by omega) (by omega) deep (by omega)
  have sum := pav_sum bad H (show t+i-1≤m by omega)
  rw [top,pow_succ'] at sum
  rw [show t+i-2=t-2+i by omega] at line
  have twice : 2^(t+i-1)=2*2^(t-2+i) := by
    rw [←pow_succ',show t-2+i+1=t+i-1 by omega]
  constructor <;> omega

theorem umb_rotate (cycle : 2^60 ≡ 1 [MOD p]) (rt : T=(t-2)%60) (i : ℕ) :
    2^(t-2+i) ≡ 2^(T+i) [MOD p] := by
  rw [pow_add,pow_add]
  exact (nym_reduce cycle rt).mul_right _

theorem umb_front (tp : 25≤t) (cycle : 2^60 ≡ 1 [MOD p]) (rt : T=(t-2)%60) (i : ℕ) :
    2^(t+i-1) ≡ 2^(T+1+i) [MOD p] := by
  rw [show t+i-1=t-2+(1+i) by omega,add_assoc T]
  exact umb_rotate cycle rt _

theorem umb_rhigh (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 25≤t) (hl : l=bayHeight d%60) (rt : T=(t-2)%60) (deep : t+i≤m)
    (top : jsnTop d (bayWidth d) (bayHeight d) (t+i-1)=2^(t+i-1)+r)
    (pr : p.Prime) (oddp : p≠2) (small : 8*p≤e) (cycle : 2^60 ≡ 1 [MOD p]) :
    (2^(T+1+i)+r)%p≠2^(l+(T+1+i))%p := by
  intro hit
  apply umb_high bad H hl (show t+i-1≤m by omega) pr oddp small cycle
  rw [top,pow_add 2 l]
  have md := umb_front tp cycle rt i
  have eq : 2^(T+1+i)+r ≡ 2^(l+(T+1+i)) [MOD p] := hit
  rw [pow_add 2 l] at eq
  exact ((md.add_right r).trans eq).trans (md.symm.mul_left _)

def umbMix (l T i r : ℕ) := 2^(i+1)*2^(T+2*l)+(2^(T+i)+r)
def umbSub (E i : ℕ) := 2^(i+1)*(2^E+1)

theorem umb_rlow (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 25≤t) (hl : l=bayHeight d%60) (em : E=e%60) (rt : T=(t-2)%60)
    (deep : t+i≤m) (bot : jsnBottom q m (t+i)=2^(t-2+i)+r)
    (dv : p∣d-1) (cycle : 2^60 ≡ 1 [MOD p]) :
    pavY d m (t+i)+umbSub E i ≡ umbMix l T i r [MOD p] := by
  have low := umb_low_eq H tp hl em deep (show t+i+1=t+(i+1) by omega) dv cycle
  rw [bot] at low
  exact low.trans (((umb_rotate cycle rt (2*l)).mul_left (2^(i+1))).add
    ((umb_rotate cycle rt i).add_right r))

theorem umb_guard (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 25≤t) (hl : l=bayHeight d%60) (em : E=e%60) (rt : T=(t-2)%60)
    (deep : t+i≤m) (bot : jsnBottom q m (t+i)=2^(t-2+i)+r)
    (pr : p.Prime) (oddp : p≠2) (small : 8*p≤e) (dv : p∣d-1) (cycle : 2^60 ≡ 1 [MOD p]) :
    (umbMix l T i r+1)%p≠umbSub E i%p := by
  intro hit
  have eq := (umb_rlow H tp hl em rt deep bot dv cycle).add_right 1
  rw [add_right_comm _ _ 1] at eq
  have hitEq : umbMix l T i r+1 ≡ umbSub E i [MOD p] := hit
  exact saffron_avoid bad pr oddp (ulmus_small bad small) (m-(t+i))
    (Nat.add_modEq_right_iff.mp (eq.trans hitEq))

#print axioms umb_parts
#print axioms umb_rotate
#print axioms umb_front
#print axioms umb_rhigh
#print axioms umb_rlow
#print axioms umb_guard

end FiveSeedForest
