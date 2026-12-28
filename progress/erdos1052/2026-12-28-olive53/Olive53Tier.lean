import Olive53Ratio

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

variable {L R k H j u v c : ℕ} {z : ℚ}

def olvLevels : List (ℕ × ℕ) :=
  [(15,43), (14,91), (13,186), (12,377), (11,759), (10,1523), (9,3050), (8,6105)]

theorem olv_levels : ∀ t ∈ olvLevels, kdnFits t.2 t.1 := by
  unfold kdnFits
  decide +kernel

/-- This exponent is only a proposal. The integer test below checks the
full power bound before using it, also when the exponent is zero. -/
def olvRadius (j u k H : ℕ) : ℕ :=
  if j ≤ k then 1 else 2 ^ min 120 ((H - (Nat.log2 (u-1)+1))/(j-k))

theorem olv_radius (j u k H : ℕ) : 0 < olvRadius j u k H := by
  unfold olvRadius
  split
  · decide
  exact Nat.two_pow_pos _

def olvCompare (L R c k u v : ℕ) : Bool :=
  ((L+1)*R*(v*(2^500+1))).blt ((L+1-c)*(R-(k+1))*(u*2^500))

theorem olv_compare (rep : gerRep v u z) (room : c ≤ L+1) (high : k+1 ≤ R)
    (upper : nrxPart L^c * nrxPart R^(k+1) ≤ z * (1+1/2^500)) :
    olvCompare L R c k u v = false := by
  have rp : 0 < R := by omega
  have left : gerRep (L+1-c) (L+1) (1-(c:ℚ)/(L+1)) := by
    refine ⟨Nat.succ_pos _, ?_⟩
    rw [Nat.cast_sub room, Nat.cast_add, Nat.cast_one, sub_div, div_self (by positivity)]
  have right : gerRep (R-(k+1)) R (((R:ℚ)-(↑(k+1:ℕ):ℚ))/R) :=
    ⟨rp, by rw [Nat.cast_sub high]⟩
  have nn : 0 ≤ ((R:ℚ)-(↑(k+1:ℕ):ℚ))/R := by rw [←right.2]; positivity
  exact ger_cmp (ger_mul left right) (ger_mul rep nmx_delta)
    ((mul_le_mul (kdn_linear L c) (kdn_weak rp (k+1)) nn (by positivity)).trans upper)

/-- If j ≤ k the denominator bound alone forces an impossible count.
Otherwise put j-(k+1) primes at L and the other k+1 at R. -/
def olvTier (L j u v k H : ℕ) : Bool :=
  let R := olvRadius j u k H
  let c := j-(k+1)
  decide (u * R^(j-k) ≤ 2^H) &&
    (decide (j ≤ k) || (decide (L ≤ R) && decide (c ≤ L+1) &&
      decide (k+1 ≤ R) && olvCompare L R c k u v))

theorem olv_tier (rep : gerRep v u z) (ok : olvBound L j u z) (fit : kdnFits H k) :
    olvTier L j u v k H = false := by
  cases eq : olvTier L j u v k H with
  | false => rfl
  | true =>
    simp only [olvTier, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at eq
    obtain ⟨more, upper⟩ := ok _ H k (olv_radius j u k H) eq.1 fit
    rcases eq.2 with bad | ⟨⟨⟨_,room⟩,high⟩,test⟩
    · exact (more.not_ge bad).elim
    rw [olv_compare rep room high upper] at test
    exact (Bool.false_ne_true test).elim

def olvStop (L j u v : ℕ) : Bool :=
  olvLevels.any fun t => olvTier L j u v t.1 t.2

theorem olv_stop (rep : gerRep v u z) (ok : olvBound L j u z) :
    olvStop L j u v = false := by
  cases eq : olvStop L j u v with
  | false => rfl
  | true =>
    obtain ⟨t, member, test⟩ := List.any_eq_true.mp eq
    exact (Bool.false_ne_true ((olv_tier rep ok (olv_levels t member)).symm.trans test)).elim

#print axioms olv_levels
#print axioms olv_radius
#print axioms olv_compare
#print axioms olv_tier
#print axioms olv_stop

end FiveSeedForest
