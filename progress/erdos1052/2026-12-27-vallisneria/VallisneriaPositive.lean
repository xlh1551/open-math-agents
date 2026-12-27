import VallisneriaGrade

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem vls_cross (ou : u%2=1) (ot : t%2=1) :
    2^(t/2+(u+3)/2)≤2^u+2^t := by
  rcases lt_trichotomy u t with lt|eq|gt
  · exact (Nat.pow_le_pow_right (by decide : 0<2)
      (show t/2+(u+3)/2≤t by omega)).trans (Nat.le_add_left _ _)
  · subst u
    rw [show t/2+(t+3)/2=t+1 by omega,pow_succ']
    omega
  exact (Nat.pow_le_pow_right (by decide : 0<2)
    (show t/2+(u+3)/2≤u by omega)).trans (Nat.le_add_right _ _)

theorem vls_positive_size (side : KalmiaSide e d j h u q C) (pp : p.Prime)
    (ou : u%2=1) (ot : t%2=1) (small : q<8*(p*2^K))
    (du : u≤Nat.log 2 p+K) (dt : t≤Nat.log 2 p+K)
    (branch : 2*j≤e ∨ u+t≤Nat.log 2 p+K) (s : ℕ) :
    uroLeft s t u q<uroRight s t u C+8*(p*2^K) ∧
      uroRight s t u C<uroLeft s t u q+8*(p*2^K) := by
  have nz : 0<p*2^K := Nat.mul_pos pp.pos (by positivity)
  have low := vls_power pp du
  have top : 2^t*C≤p*2^K := by
    rcases side with ⟨rfl,_⟩|⟨rfl,f,a,_,above⟩
    · rw [mul_one]
      exact vls_power pp dt
    have := above.split
    have := above.lt
    rw [←pow_add]
    exact vls_power pp (by omega)
  have cp : 0<C := by
    rcases side with ⟨rfl,_⟩|⟨rfl,_⟩ <;> positivity
  have tc := Nat.le_mul_of_pos_right (2^t) cp
  have fp : 0<2^(t/2+(u+3)/2) := by positivity
  have ff := vls_cross ou ot
  unfold uroLeft uroRight
  split <;> constructor <;> omega

theorem vls_positive (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (pp : p.Prime) (fac : e=p*r) (shift : r=m*(p-1)+t) (tt : 7≤t) (ke : 64*K≤e)
    (du : u≤Nat.log 2 p+K) (dt : t≤Nat.log 2 p+K)
    (branch : 2*bayWidth d≤e ∨ u+t≤Nat.log 2 p+K)
    (fail : e+u+15<4*bayHeight d+(2*Nat.log 2 p+2*K+19)) :
    0<K ∧ ∃ q C, KalmiaSide e d (bayWidth d) (bayHeight d) u q C ∧
      ∃ s : ℕ, s<2 ∧ UroSigned K p (uroLeft s t u q) (uroRight s t u C) := by
  obtain ⟨q,C,_,side,_,_,ou,_,small⟩ := vls_grade (K:=K) (t:=0) bad dist pp (by omega)
  rw [pow_zero,one_mul] at small
  have cap : 2^t<2*(p*2^K) := by
    have := vls_power pp dt
    omega
  obtain ⟨ot,s,hs,md,ne⟩ := uro_shift_sign bad dist side pp fac shift tt ke cap
  obtain ⟨hx,hy⟩ := vls_positive_size side pp ou ot small du dt branch s
  exact ⟨vls_nonzero md ne hx hy,q,C,side,s,hs,
    vls_difference (md.of_dvd (dvd_mul_left p 8)) ne hx hy⟩

theorem vls_data {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p*r) (shift : r=m*(p-1)+t) (tt : 7≤t) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let u := elmDistance e (2*j)
    u≤Nat.log 2 p → t≤Nat.log 2 p → (2*j≤e ∨ u+t≤Nat.log 2 p) →
      4*bayHeight d+min (Nat.log 2 e+u) (2*Nat.log 2 p+19)≤e+u+15 := by
  intro e j u du dt branch
  by_contra! miss
  have bad : PoppyBad e d := ⟨n,S,D,free,rfl,by omega⟩
  have pos := (vls_positive (u:=u) (K:=0) bad rfl pp fac shift tt
    (by omega) du dt branch (by omega)).1
  omega

theorem vls_data_nineteen {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p*r) (shape : r+12=19*p)
    (base : 20≤Nat.log 2 p)
    (width : elmDistance (padicValNat 2 n) (2*bayWidth d)≤13) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  have pos := pp.pos
  have shift : r=19*(p-1)+7 := by omega
  have lim := uro_shift_small (b:=4) pp fac shift (by decide) (by decide) (by decide)
  have hit := vls_data D free pp fac shift (by decide) (by omega) (by omega) (Or.inr (by omega))
  omega

#print axioms vls_cross
#print axioms vls_positive_size
#print axioms vls_positive
#print axioms vls_data
#print axioms vls_data_nineteen

end FiveSeedForest
