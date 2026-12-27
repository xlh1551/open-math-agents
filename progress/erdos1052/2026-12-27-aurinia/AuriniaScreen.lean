import AuriniaFirst

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {p b j C : ℕ} {S T : Finset ℕ}

-- Binary powering as in FiveTwelveIntermediatePrimes. Use one step
-- per binary digit and reduce each product immediately.
def aurDigits (q x : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%q
  | f+1, e =>
    let y := aurDigits q x f (e/2)
    (y*y*(if e%2=0 then 1 else x))%q

def aurPow (q x e : ℕ) := aurDigits q x (e.log2+1) e

theorem aur_digits (q x f e : ℕ) (bound : e<2^f) :
    (aurDigits q x f e : ZMod q)=(x:ZMod q)^e := by
  induction f generalizing e with
  | zero =>
    have : e=0 := by simpa using bound
    subst e
    simp [aurDigits,ZMod.natCast_mod]
  | succ t ih =>
    rw [pow_succ] at bound
    rw [aurDigits,ZMod.natCast_mod]
    push_cast
    rw [ih _ (by omega)]
    split_ifs with ev
    · conv_rhs => rw [show e=e/2+e/2 by omega,pow_add]
      simp
    · conv_rhs => rw [show e=e/2+e/2+1 by omega,pow_succ,pow_add]

theorem aur_cast (q x e : ℕ) : (aurPow q x e : ZMod q)=(x:ZMod q)^e :=
  aur_digits q x _ e (by rw [Nat.log2_eq_log_two];exact Nat.lt_pow_succ_log_self (by decide) _)

def AurEligible (q : ℕ) : Prop :=
  7≤q ∧ q%3=1 ∧ q≠19 ∧ q≠79 ∧
  aurPow q 2 (q-1)%q=1 ∧ aurPow q 3 (q-1)%q=1

instance aurEligibleDec (q : ℕ) : Decidable (AurEligible q) := by
  unfold AurEligible
  infer_instance

theorem aur_test {q a : ℕ} (qp : q.Prime) (low : 0<a) (high : a<q) :
    aurPow q a (q-1)%q=1 := by
  have co : Nat.Coprime a q := (qp.coprime_iff_not_dvd.mpr
    (fun h => high.not_ge (Nat.le_of_dvd low h))).symm
  have ft := Nat.ModEq.pow_card_sub_one_eq_one qp co
  have cast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ft
  rw [Nat.cast_pow] at cast
  have h := (ZMod.natCast_eq_natCast_iff _ _ q).mp ((aur_cast q a (q-1)).trans cast)
  exact Eq.trans h (Nat.mod_eq_of_lt qp.one_lt)

theorem aur_eligible {q : ℕ} (m : T∈ascCandidates S p) (qm : q∈T) : AurEligible q := by
  obtain ⟨lo,qp,res,out⟩ := aub_spec m qm
  refine ⟨lo,res,?_,?_,aur_test qp (by decide) (by omega),aur_test qp (by decide) (by omega)⟩
  all_goals
    intro eq
    apply out
    rw [eq]
    rcases (asc_mem.mp m).2.1 with h|h <;> rw [h] <;> decide

#print axioms aur_digits
#print axioms aur_cast
#print axioms aur_test
#print axioms aur_eligible

end FiveSeedForest
