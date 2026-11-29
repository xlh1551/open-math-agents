import FiveBothSemiprimeCount
import FiveLowCubic
namespace FiveBothSemi
open Finset FiveNoFive FermatSquarefree FiveBothOrders
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

/-- The order of -2 recovers the exact divisor index of a squarefree cyclotomic block. -/
theorem neg_block_order {n d q : ℕ} {S : Finset ℕ} (D : Data n S)
    (dp : 0<d) (da : d∣padicValNat 2 n) (qm : q∈(block d).primeFactors) :
    orderOf (-2:ZMod q)=d := by
  obtain ⟨qp,div,_⟩ := Nat.mem_primeFactors.mp qm
  have res := D.residue
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  let k := orderOf (-2:ZMod q)
  have kd : k∣d := index_order (odd.of_dvd_nat da) (div.trans (block_dvd dp))
  have posOrder := block_order qp div da odd (seed_squarefree D)
  have sq : (2:ZMod q)^(2*k)=1 := by
    have hk := pow_orderOf_eq_one (-2:ZMod q)
    have s : ((-2:ZMod q)^k)^2=1 := by rw [show (-2:ZMod q)^k=1 from hk,one_pow]
    rw [←pow_mul,mul_comm,pow_mul] at s
    simpa only [neg_sq,←pow_mul] using s
  have dk := orderOf_dvd_of_pow_eq_one sq
  rw [posOrder] at dk
  exact Nat.dvd_antisymm kd ((Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp dk)

private theorem low_exceptions :
    FiveBinaryPool.allowed.all (fun t => !exceptions.contains t.1)=true := by decide +kernel

theorem low_block_large {n p r : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (low : n.factorization 11=2)
    (pp : p.Prime) (rp : r.Prime) (p4 : p%4=3) (r4 : r%4=3)
    (da : p*r∣padicValNat 2 n) {q : ℕ} (qm : q∈(block (p*r)).primeFactors) :
    billionThreshold<q := by
  by_contra! small
  obtain ⟨qp,div,_⟩ := Nat.mem_primeFactors.mp qm
  have dp := Nat.mul_pos pp.pos rp.pos
  have hit := div.trans ((block_dvd dp).trans (binary_lift D da))
  obtain ⟨k,mem,ka⟩ := (FiveBinaryPool.small_seed_iff D big h13 low qp small).mp hit
  have raw : FiveBinaryPool.allowed.all (fun t => FiveBinaryPool.rows.contains t)=true := by decide +kernel
  have eq := FiveBinaryPool.row_exact (List.contains_iff_mem.mp (List.all_eq_true.mp raw (k,q) mem))
  have actual := neg_block_order D dp da qm
  have ke : k=p*r := eq.symm.trans actual
  rw [ke] at mem
  have into : FiveBinaryPool.allowed.all (fun t => allowed.contains t)=true := by decide +kernel
  have both := List.contains_iff_mem.mp (List.all_eq_true.mp into (p*r,q) mem)
  have bad := primitive_small_case pp rp p4 r4 (survive D both da)
  have none := List.all_eq_true.mp low_exceptions (p*r,q) mem
  simp at none
  exact none bad

theorem low_two_direct {n p r : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (low : n.factorization 11=2)
    (pp : p.Prime) (rp : r.Prime) (ne : p≠r) (p4 : p%4=3) (r4 : r%4=3)
    (da : p*r∣padicValNat 2 n) : 2≤(large (block (p*r)).primeFactors billionThreshold).card := by
  rw [show large (block (p*r)).primeFactors billionThreshold = (block (p*r)).primeFactors from
    Finset.filter_true_of_mem fun _ m => low_block_large D big h13 low pp rp p4 r4 da m]
  exact double_index_factors D da (Or.inl ⟨p,r,pp,rp,ne,p4,r4,rfl⟩)
end FiveBothSemi
#print axioms FiveBothSemi.low_block_large
#print axioms FiveBothSemi.low_two_direct
