import FiveBothSquarefree
import FiveLowCubic
import OddFiveSeedArithmetic
namespace FiveBothRadical
open Finset FiveNoFive FiveBothOrders FiveBothSquarefree
def rad (b : ℕ) := ∏p∈b.primeFactors,p

theorem rad_dvd (b : ℕ) : rad b∣b := b.prod_primeFactors_dvd
private theorem keeps {b d : ℕ} (nz : b≠0) (sd : Squarefree d) (dv : d∣b) : d∣rad b := by
  have h := Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => x) (Nat.primeFactors_mono dv nz)
  rw [Nat.prod_primeFactors_of_squarefree sd] at h
  exact h

theorem small_iff_rad_of_rows {n b q : ℕ} {S : Finset ℕ} (D : Data n S)
    (ba : b∣padicValNat 2 n) (rows : HasRows b) (qp : q.Prime) (cap : q≤1000000000) :
    q∣2^b+1 ↔ q∣2^(rad b)+1 := by
  have res := D.residue
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  have bpos := Nat.pos_of_dvd_of_pos ba (show 0<padicValNat 2 n by omega)
  have rb := rad_dvd b
  constructor
  · intro hit
    obtain ⟨d,m,dv⟩ := rows qp cap hit
    have sf := every_index (d,q) (survive D m (dv.trans ba))
    have dv' := keeps bpos.ne' sf dv
    have eq := exact_orders (d,q) m
    have one := orderOf_dvd_iff_pow_eq_one.mp (eq ▸ dv' : orderOf (-2:ZMod q)∣rad b)
    rw [(odd.of_dvd_nat (rb.trans ba)).neg_pow] at one
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -one
  · exact fun hit => hit.trans (OddFiveSeeds.odd_divisor_seed (b:=2) (odd.of_dvd_nat ba) rb)

theorem low_same_factors {n b : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (low : n.factorization 11=2) (ba : b∣padicValNat 2 n) :
    (2^b+1).primeFactors.filter (·≤1000000000) = (2^(rad b)+1).primeFactors.filter (·≤1000000000) := by
  ext q
  constructor
  · intro member
    obtain ⟨m,cap⟩ := mem_filter.mp member
    obtain ⟨qp,hit,_⟩ := Nat.mem_primeFactors.mp m
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,
      (small_iff_rad_of_rows D ba (low_divisor_rows D big h13 low ba) qp cap).mp hit,
      Nat.succ_ne_zero _⟩,cap⟩
  · intro member
    obtain ⟨m,cap⟩ := mem_filter.mp member
    obtain ⟨qp,hit,_⟩ := Nat.mem_primeFactors.mp m
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,
      (small_iff_rad_of_rows D ba (low_divisor_rows D big h13 low ba) qp cap).mpr hit,
      Nat.succ_ne_zero _⟩,cap⟩

theorem low_radical_cubic {n b : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (low : n.factorization 11=2) (ba : b∣padicValNat 2 n) :
    (∏q∈(2^b+1).primeFactors.filter (·≤1000000000),q)^2≤54*(rad b)^3 := by
  rw [low_same_factors D big h13 low ba]
  exact low_small_cubic D big h13 low ((rad_dvd b).trans ba)
end FiveBothRadical
#print axioms FiveBothRadical.low_same_factors
#print axioms FiveBothRadical.low_radical_cubic
