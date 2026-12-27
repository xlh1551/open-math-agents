import UrospermumShiftSign

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem uro_shift_size (fac : e=p*r) (ou : u%2=1) (orr : t%2=1)
    (small : 16*q^2<2^u*e) (du : 2^u<2*(p*2^K))
    (cap : 2^t<2*(p*2^K)) (top : 2^t*C<2*(p*2^K))
    (prod : r*2^u≤256*p*(2^K)^2) (s : ℕ) :
    uroLeft s t u q<8*(p*2^K) ∧ uroRight s t u C<8*(p*2^K) := by
  have qq : q<4*(p*2^K) := by
    have bound : 16*q^2<16*(4*(p*2^K))^2 := calc
      16*q^2 < 2^u*e := small
      _ = p*(r*2^u) := by rw [fac];ring
      _ ≤ p*(256*p*(2^K)^2) := Nat.mul_le_mul_left _ prod
      _ = 16*(4*(p*2^K))^2 := by ring
    by_contra! le
    exact bound.not_ge (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left le 2))
  have ff : 2^(t/2+(u+3)/2)≤4*(p*2^K) := by
    have bound : (2^(t/2+(u+3)/2))^2≤(4*(p*2^K))^2 := calc
      (2^(t/2+(u+3)/2))^2 = 4*(2^u*2^t) := by
        rw [←pow_mul,show (4:ℕ)=2^2 by decide,←pow_add,←pow_add,
          show (t/2+(u+3)/2)*2=2+(u+t) by omega]
      _ ≤ 4*(2*(p*2^K)*(2*(p*2^K))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul du.le cap.le)
      _ = (4*(p*2^K))^2 := by ring
    by_contra! lt
    exact bound.not_gt (Nat.pow_lt_pow_left lt (by decide))
  unfold uroLeft uroRight
  split <;> constructor <;> omega

theorem uro_shift_bounds (bad : PoppyBad e d)
    (dist : u=elmDistance e (2*bayWidth d)) (side : KalmiaSide e d (bayWidth d) (bayHeight d) u q C)
    (pp : p.Prime) (fac : e=p*r) (shift : r=m*(p-1)+t) (tt : 7≤t) (ke : 64*K≤e)
    (du : 2^u<2*(p*2^K)) (cap : 2^t<2*(p*2^K))
    (branch : 2*bayWidth d≤e ∨ 2^t*2^u<2*(p*2^K)) (prod : r*2^u≤256*p*(2^K)^2) :
    0<K ∧ ∃ s : ℕ, s<2 ∧ UroSigned K p (uroLeft s t u q) (uroRight s t u C) := by
  have top : 2^t*C<2*(p*2^K) := by
    rcases side with ⟨rfl,_⟩|⟨rfl,f,a,_,above⟩
    · rwa [mul_one]
    have := above.split
    have := above.lt
    exact branch.resolve_left (by omega)
  obtain ⟨ot,s,hs,md,ne⟩ := uro_shift_sign bad dist side pp fac shift tt ke cap
  have large := (quill_facts bad).2.2.1
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  have res := D.residue
  have ou : u%2=1 := by unfold elmDistance at dist;omega
  obtain ⟨hx,hy⟩ := uro_shift_size fac ou ot
    (oncPrior_kalmia_small side fail (by omega)) du cap top prod s
  obtain ⟨pos,hit⟩ := uro_difference md ne hx hy
  exact ⟨pos,s,hs,hit⟩

theorem uro_shift_data {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p*r) (shift : r=m*(p-1)+t) (tt : 7≤t) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let u := elmDistance e (2*j)
    2^u<2*p → 2^t<2*p → (2*j≤e ∨ 2^t*2^u<2*p) → r*2^u≤256*p →
      4*bayHeight d+Nat.log 2 e≤e+15 := by
  intro e j u du cap branch prod
  by_contra! fail
  have bad : PoppyBad e d := ⟨n,S,D,free,rfl,fail⟩
  obtain ⟨q,C,side⟩ := uro_side (u:=u) bad rfl
  have pos := (uro_shift_bounds (K:=0) bad rfl side pp fac shift tt (by omega)
    (by simpa using du) (by simpa using cap) (by simpa using branch) (by simpa using prod)).1
  omega

#print axioms uro_shift_size
#print axioms uro_shift_bounds
#print axioms uro_shift_data

end FiveSeedForest
