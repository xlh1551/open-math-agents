import Amaryllis53Scan

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 12000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {p n C : ℕ} {S : Finset ℕ} {test : ℕ → Bool}

/-- Different initial values may use different pieces and depth budgets.
Only the selected starting value needs to be covered by that piece. -/
def amlChecks (C : ℕ) (test : ℕ → Bool) : Prop :=
  ∀ p : ℕ, ∃ (gate : ℕ → Bool) (f : ℕ), gate p = true ∧ amlPart C test gate f = true

/-- A successful call for a genuine prime checks the prime itself.
Whenever there is room for a parent, the call also gives a successful
scan at some remaining depth. Exhaustion could never supply that scan. -/
theorem aml_reach (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (cap : C < 58000*58000) (checks : amlChecks C test)
    (pm : p ∈ kdnOutside n S false) (low : 58000 ≤ p) (high : p+1 ≤ C) :
    test p = true ∧ (2*p ≤ C → ∃ f, amlWalk C test f p = true) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    obtain ⟨pos,r,w,eq,cover,step⟩ := aml_factor D large cost at60 pm (high.trans_lt cap)
    have reached : ∃ f, amlNode C test (amlWalk C test f) p = true := by
      rcases step with unit | ⟨rm,early,lt,twice⟩
      · subst r
        obtain ⟨gate,f,active,ok⟩ := checks p
        exact ⟨f,aml_start pos eq cover low high active ok⟩
      have room := twice.trans high
      obtain ⟨f,ok⟩ := (ih r lt rm early (by omega)).2 room
      exact aml_walk (by omega) pos eq cover low high ok
    obtain ⟨f,ok⟩ := reached
    obtain ⟨po, out⟩ := mem_sdiff.mp (mem_sdiff.mp pm).1
    obtain ⟨_,prime,res⟩ := crl_plain D po out
    obtain ⟨pass,next⟩ := aml_node prime res low ok
    exact ⟨pass,fun room => ⟨f,next room⟩⟩

def amlList (L : List ℕ) (p : ℕ) : Bool := p%3072 != 1 || L.contains p

/-- A certified list bounds the possible roots in the whole range,
including those supplied through arbitrarily many ordinary children. -/
theorem aml_roots {L : List ℕ} (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (cap : C < 58000*58000) (checks : amlChecks C (amlList L))
    (pm : p ∈ crdOutside n S \ S) (root : yrrRoot n S p) (small : p+1 ≤ C) :
    p ∈ L := by
  have shape := (scl_equality D large cost).1
  have four := ((trx_complete D large cost).2 at60).1
  have big := ywx_complete D large cost at60 pm root
  have step := (yrr_root D large shape four pm root).1
  have res : p%3072 = 1 := by omega
  have mem : p ∈ kdnOutside n S false := by rwa [ado_outside]
  have pass := (aml_reach D large cost at60 cap checks mem (by omega) small).1
  simpa only [amlList, res, bne_self_eq_false, Bool.false_or, List.contains_iff_mem] using pass

#print axioms aml_reach
#print axioms aml_roots

end FiveSeedForest
