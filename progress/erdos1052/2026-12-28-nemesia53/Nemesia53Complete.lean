import Nemesia53Bound
import Nemesia53Pack

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600

def nmxNum (b : Bool) (h : ChvVector) : ℕ :=
  chvProduct 53 h * (if b then 128 else 1)

def nmxDen (b : Bool) (h : ChvVector) : ℕ :=
  2^fmtBits h * (if b then 121 else 1)

/-- The target is a/d and the running ratio is x/y. Reject equality
in the lower test. The upper test allows equality and includes the
dyadic error in the target. -/
def nmxCut (a d x y : ℕ) (zs : List ℕ) (e : ℕ) : Bool :=
  Bool.not ((y*a).blt (x*d)) ||
    (y*nmxScale*(a*(2^500+1))).blt (x*nmxCell zs e*(d*2^500))

variable {b : Bool} {h : ChvVector} {L e a d x y : ℕ} {A zs : List ℕ}
    {O F : Finset ℕ} {R : List MyxRow} {r u : ℚ}

theorem nmx_target (b : Bool) (h : ChvVector) :
    gerRep (nmxNum b h) (nmxDen b h) (nrxU b h) := by
  unfold nmxNum nmxDen nrxU ecpU
  apply ger_mul
  · exact ⟨Nat.two_pow_pos _, by rw [Nat.cast_pow, Nat.cast_ofNat]⟩
  cases b <;> norm_num [gerRep]

theorem nmx_update (price : gerRep x y r) (p : ℕ) :
    gerRep (x*p) (y*(p+1)) (r * nrxPart p) :=
  ger_mul price (nmx_part p)

theorem nmx_delta : gerRep (2^500+1) (2^500) (1+1/2^500) := by
  refine ⟨Nat.two_pow_pos _, ?_⟩
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, add_div, div_self (by positivity)]

theorem nmx_strict (target : gerRep a d u) (price : gerRep x y r) (lt : u < r) :
    (y*a).blt (x*d) = true := by
  have dp : 0 < (d:ℚ) := by exact_mod_cast target.1
  have yp : 0 < (y:ℚ) := by exact_mod_cast price.1
  rw [←target.2, ←price.2, div_lt_div_iff₀ dp yp, mul_comm (a:ℚ) (y:ℚ)] at lt
  rw [Nat.blt_eq]
  exact_mod_cast lt

theorem nmx_small (ok : nerPossible b h L O A R e r F) : e ≤ 50 := by
  obtain ⟨ctx, _, X, Y, used, dis, _, _, spent, _⟩ := ok
  exact (ner_budget ctx used dis spent).2

theorem nmx_cut (table : nmxTable L R zs = true) (ok : nerPossible b h L O A R e r F)
    (target : gerRep a d (nrxU b h)) (price : gerRep x y r) :
    nmxCut a d x y zs e = false := by
  obtain ⟨nn, strict, upper⟩ := ner_price ok
  have bound := (mul_le_mul_of_nonneg_left (nmx_bound table (nmx_small ok)) nn).trans upper
  have cmp := ger_cmp (ger_mul price (nmx_val zs e)) (ger_mul target nmx_delta) bound
  rw [nmxCut, nmx_strict target price strict, Bool.not_true, Bool.false_or, cmp]

/-- The exact target and any representation of the running ratio pass
both integer comparisons along a feasible path. -/
theorem nmx_complete (table : nmxTable L R zs = true) (ok : nerPossible b h L O A R e r F)
    (price : gerRep x y r) :
    nmxCut (nmxNum b h) (nmxDen b h) x y zs e = false :=
  nmx_cut table ok (nmx_target b h) price

/-- For the actual vector one compatible mask, the verified table and
a feasible initial state coexist at cutoff 22,000. -/
theorem nmx_root {n : ℕ} {S : Finset ℕ} (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (ha : b = true ↔ n.factorization 11 = 2) :
    let h := chvVector (sourceForest n S 2) 53
    let O := kdnOutside n S b
    let e := nrxSlots b (fmtBits h)
    ∃ M, (h,M) ∈ mmxGroups b ∧ ∃ A ∈ M,
      let R := nrxRows 22000 (nmxCatalogue b M)
      let zs := nmxBuild 22000 R
      nmxTable 22000 R zs = true ∧ nerPossible b h 22000 O A R e 1 ∅ ∧
        nmxCut (nmxNum b h) (nmxDen b h) 1 1 zs e = false := by
  intro h O e
  obtain ⟨M, hit, A, pick, _, start⟩ := ner_complete D large shape cost ha
  obtain ⟨catalogue, table⟩ := nmx_catalogues b hit
  have ok := start 22000 (by decide) _ catalogue
  have one : gerRep 1 1 1 := by norm_num [gerRep]
  exact ⟨M, hit, A, pick, table, ok, nmx_complete table ok one⟩

#print axioms nmx_target
#print axioms nmx_update
#print axioms nmx_delta
#print axioms nmx_strict
#print axioms nmx_small
#print axioms nmx_cut
#print axioms nmx_complete
#print axioms nmx_root

end FiveSeedForest
