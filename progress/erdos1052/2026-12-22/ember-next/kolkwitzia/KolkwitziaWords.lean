import JuncusTiles

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def kolLead (d a : ℕ) : ℕ := 2^a*(2^bayHeight d-1)-1

def kolHigh (d a i : ℕ) : ℕ := kolLead d a * 2^i + urtX d a i

def kolLow (d u a t q m i : ℕ) : ℕ := steBase d u a t * 2^i + rdoV q m a i

theorem kol_high (H : DorRun e d u g m t f x q a) (hi : i<a) :
    (d-1)/2^(bayWidth d-bayHeight d-(a+i))=kolHigh d a i := by
  have rm := H.room
  have sz := H.size
  have hc := H.main.main.hc
  have hp : 1≤bayHeight d := (dor_wei_phase H).1 ▸ Nat.mod_le (bayHeight d) 1260
  have large : 2^1≤2^bayHeight d := Nat.pow_le_pow_right (by decide) hp
  have pos : 0<(2:ℕ)^a*(2^bayHeight d-1) :=
    Nat.mul_pos (by positivity) (by omega)
  obtain ⟨top,bound⟩ := dor_rdo_top H hi
  have eq := H.main.band.sum
  generalize hx : 2^bayWidth d-d=E at eq
  rw [show bayWidth d=bayHeight d+(a+i)+(bayWidth d-bayHeight d-(a+i)) by omega,
    pow_add] at eq
  have fl := endive_floor H.main.band.pos eq (by positivity)
  unfold jsnTop at top
  rw [hx] at top
  rw [top] at fl
  have z : kolLead d a+1+2^a=2^bayHeight d*2^a := by
    unfold kolLead
    rw [Nat.sub_add_cancel pos,←Nat.mul_succ,Nat.succ_eq_add_one,
      Nat.sub_add_cancel (by omega : 1≤2^bayHeight d),mul_comm]
  have rel := congrArg (fun y => y*2^i) z
  rw [add_mul,add_mul,one_mul,mul_assoc,←pow_add] at rel
  rw [pow_add 2 (bayHeight d) (a+i)] at fl
  unfold kolHigh urtX
  omega

theorem kol_low (H : DorRun e d u g m t f x q a) (hi : i<a) :
    (d-1)/2^(m-(a+i+1))=kolLow d u a t q m i := by
  rw [dor_ste_low H hi,kolLow,mul_comm]

def KolStep (P Q : ℕ → ℕ) (b : ℕ) : Prop :=
  P (b+60)=P b*2^60+(2^60-1) ∧ Q (b+60)=Q b*2^60

structure KolWords (e d N : ℕ) (P Q : ℕ → ℕ) : Prop where
  bad : PoppyBad e d
  large : 65536≤e
  endpt : 1260∣N
  left : ∀ i, i≤N → ∃ j : ℕ, (d-1)/2^j=P i
  right : ∀ i, i≤N → ∃ j : ℕ, (d-1)/2^j=Q i
  blocks : ∀ b, 60∣b → b<N → KolStep P Q b ∨ KolStep Q P b

theorem kol_swap {P Q : ℕ → ℕ} (H : KolWords e d N P Q) : KolWords e d N Q P :=
  ⟨H.bad,H.large,H.endpt,H.right,H.left,fun b al lt => (H.blocks b al lt).symm⟩

theorem kol_words (H : DorRun e d u g m t f x q a) :
    KolWords e d (a-1260) (kolLow d u a t q m) (kolHigh d a) := by
  have dv := (dor_wei_phase H).2.1
  have ap := H.ap
  refine ⟨H.bad,H.main.large,by omega,fun i le => ⟨_,kol_low H (by omega : i<a)⟩,
    fun i le => ⟨_,kol_high H (by omega : i<a)⟩,?_⟩
  intro b align lt
  have block := jnc_blocks H (by omega : b+61<a) align
  unfold KolStep kolLow kolHigh
  rcases block with ⟨c,v⟩|⟨c,v⟩
  · left
    rw [c,v,pow_add]
    constructor <;> ring
  right
  rw [c,v,pow_add]
  constructor <;> ring

#print axioms kol_high
#print axioms kol_low
#print axioms kol_swap
#print axioms kol_words

end FiveSeedForest
