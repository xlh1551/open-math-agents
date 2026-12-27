import UrospermumRoom

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D F K L M P R T X Y a b c d e f h i j k n o p q r s u v w x y : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem uro_size (fac : e=p*r) (ou : u%2=1) (orr : r%2=1)
    (small : 16*q^2<2^u*e) (du : 2^u<2*(p*2^K))
    (cap : 2^r<2*(p*2^K)) (top : 2^r*C<2*(p*2^K))
    (prod : r*2^u≤256*p*(2^K)^2) (s : ℕ) :
    uroLeft s r u q<8*(p*2^K) ∧ uroRight s r u C<8*(p*2^K) := by
  have qq : q<4*(p*2^K) := by
    have bound : 16*q^2<16*(4*(p*2^K))^2 := calc
      16*q^2 < 2^u*e := small
      _ = p*(r*2^u) := by rw [fac];ring
      _ ≤ p*(256*p*(2^K)^2) := Nat.mul_le_mul_left _ prod
      _ = 16*(4*(p*2^K))^2 := by ring
    by_contra! le
    exact bound.not_ge (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left le 2))
  have ff : 2^(r/2+(u+3)/2)≤4*(p*2^K) := by
    have bound : (2^(r/2+(u+3)/2))^2≤(4*(p*2^K))^2 := calc
      (2^(r/2+(u+3)/2))^2 = 4*(2^u*2^r) := by
        rw [←pow_mul,show (4:ℕ)=2^2 by decide,←pow_add,←pow_add,
          show (r/2+(u+3)/2)*2=2+(u+r) by omega]
      _ ≤ 4*(2*(p*2^K)*(2*(p*2^K))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul du.le cap.le)
      _ = (4*(p*2^K))^2 := by ring
    by_contra! lt
    exact bound.not_gt (Nat.pow_lt_pow_left lt (by decide))
  unfold uroLeft uroRight
  split <;> constructor <;> omega

def UroSigned (K p x y : ℕ) : Prop :=
  ∃ c : ℕ, 0<c ∧ c<2^(K+3) ∧ (x+p*c=y ∨ y+p*c=x)

theorem uro_difference (md : x ≡ y [MOD 8*p]) (ne : x≠y)
    (hx : x<8*(p*2^K)) (hy : y<8*(p*2^K)) : 0<K ∧ UroSigned K p x y := by
  have pos : 0<K := by
    by_contra! zero
    rw [show K=0 by omega,pow_zero,mul_one] at hx hy
    exact ne (md.eq_of_lt_of_lt hx hy)
  have step (a b : ℕ) (lt : a<b) (hit : a ≡ b [MOD 8*p]) (le : b<8*(p*2^K)) :
      ∃ c : ℕ, 0<c ∧ c<2^(K+3) ∧ a+p*c=b := by
    obtain ⟨c,hc,eq⟩ := hlsPrior_jade_difference lt (hit.of_dvd (dvd_mul_left p 8))
    refine ⟨c,hc,Nat.lt_of_mul_lt_mul_left (a:=p) ?_,eq⟩
    rw [pow_add,show p*(2^K*2^3)=8*(p*2^K) by ring]
    omega
  refine ⟨pos,?_⟩
  rcases lt_or_gt_of_ne ne with lt|gt
  · obtain ⟨c,hc,le,eq⟩ := step x y lt md hy
    exact ⟨c,hc,le,Or.inl eq⟩
  obtain ⟨c,hc,le,eq⟩ := step y x gt md.symm hx
  exact ⟨c,hc,le,Or.inr eq⟩

theorem uro_quotient (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (side : KalmiaSide e d (bayWidth d) (bayHeight d) u q C)
    (pp : p.Prime) (fac : e=p*r) (proper : 1<r) (ke : 64*K≤e)
    (du : 2^u<2*(p*2^K)) (top : 2^r*C<2*(p*2^K))
    (prod : r*2^u≤256*p*(2^K)^2) :
    0<K ∧ ∃ s : ℕ, s<2 ∧ UroSigned K p (uroLeft s r u q) (uroRight s r u C) := by
  have cp : 0<C := by
    rcases side with ⟨rfl,_⟩|⟨rfl,_⟩ <;> positivity
  have cap := (Nat.le_mul_of_pos_right (2^r) cp).trans_lt top
  have ne := uro_no_exact bad dist side fac proper ke cap
  have large := (quill_facts bad).2.2.1
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  have res := D.residue
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  have ou : u%2=1 := by unfold elmDistance at dist;omega
  have orr := Nat.odd_iff.mp (Nat.odd_mul.mp (show Odd (p*r) from fac ▸ odd)).2
  have rr := uroPrior_kalmia_factor res (no_five_index D) fac proper
  obtain ⟨_,_,dv⟩ := (camellia_residue D free).resolve_left fail.not_ge
  obtain ⟨s,hs,md,diff⟩ := uro_sign side odd (by omega) dv pp fac rr ne
  obtain ⟨hx,hy⟩ := uro_size fac ou orr (oncPrior_kalmia_small side fail (by omega)) du cap top prod s
  obtain ⟨pos,hit⟩ := uro_difference md diff hx hy
  exact ⟨pos,s,hs,hit⟩

#print axioms uro_size
#print axioms uro_difference
#print axioms uro_quotient

end FiveSeedForest
