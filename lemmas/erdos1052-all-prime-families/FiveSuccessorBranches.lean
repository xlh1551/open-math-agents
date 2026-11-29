import FiveSuccessorDivisorGrowth
namespace FiveSuccessorPool
open FiveNoFive FivePrimeComplementRule FermatSquarefree Finset
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

/-- A large factor coming from a prime index recovers that index from its signed order. -/
theorem recover_prime_index {d q : ℕ} (dp : d.Prime) (od : Odd d)
    (large : 3<q) (dv : q∣2^d+1) : orderOf (-2:ZMod q)=d := by
  rcases (Nat.dvd_prime dp).mp (index_order od dv) with one|h
  · have eq := orderOf_eq_one_iff.mp one
    have z : ((3:ℕ):ZMod q)=0 := by linear_combination -eq
    have h := Nat.le_of_dvd (by decide : 0<3) ((ZMod.natCast_eq_zero_iff _ _).mp z)
    omega
  · exact h

/-- Every prime divisor other than seven of the exponent labels its own large successor prime. -/
theorem prime_divisor_orders {n u R : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (om : R∈ordinary n S)
    (res : u%6=1) (five : ¬5∣u) (hit : 2^u+1∣3*(R+1))
    (scan : FiveBothPool.poolTree.allUpTo 1000000000 test=true)
    (numbers : ∀k : ℕ,k%6=1 → ¬5∣k → 2^k+1∣product → k=1 ∨ k=7) :
    u.primeFactors.erase 7 ⊆ (aboveBillion n S R).image (fun q => orderOf (-2:ZMod q)) := by
  classical
  intro d dm
  obtain ⟨d7,df⟩ := mem_erase.mp dm
  have dp := Nat.prime_of_mem_primeFactors df
  have du := Nat.dvd_of_mem_primeFactors df
  have uodd : Odd u := Nat.odd_iff.mpr (by omega)
  have od := uodd.of_dvd_nat du
  have three : ¬3∣d := fun e => (by omega : ¬3∣u) (e.trans du)
  have d5 : ¬5∣d := fun e => five (e.trans du)
  have dh := (OddFiveSeeds.odd_divisor_seed (b:=2) uodd du).trans hit
  have r := divisor_residue D om od three d5 dh
  obtain ⟨q,oq,hi,child,bin⟩ := large_factor_from D big h13 om r d5 dh dp.ne_one d7 scan numbers
  obtain ⟨rn,R2,rs⟩ := mem_filter.mp om
  have simpleR := simple D (Nat.prime_of_mem_primeFactors rn) R2 (Nat.dvd_of_mem_primeFactors rn) rs
  exact mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_filter.mpr ⟨oq,hi⟩,by
    simpa only [simpleR,pow_one,add_comm] using child⟩,recover_prime_index dp od (by omega) bin⟩

theorem prime_block_branch_count {n p : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (pp : p.Prime) (pa : p∣padicValNat 2 n)
    (high : 32≤p) (rp : (block p).Prime)
    (scan : FiveBothPool.poolTree.allUpTo 1000000000 test=true)
    (numbers : ∀k : ℕ,k%6=1 → ¬5∣k → 2^k+1∣product → k=1 ∨ k=7) :
    (((p-2)/5).primeFactors.erase 7).card+1≤(orderFamily n S p).card := by
  classical
  obtain ⟨om,_,d5,n25⟩ := prime_block_shift D pp pa rp
  let u := (p-2)/5
  obtain ⟨v,hv⟩ := d5
  have pu : p-2=5*u := by dsimp [u];omega
  have resP := index_one_mod_six D pp pa
  have u6 : u%6=1 := by omega
  have u5 : ¬5∣u := by omega
  have form := prime_block_formula pp (by omega)
  have base : 2^p=4*2^(p-2) := by
    conv_lhs => rw [show p=2+(p-2) by omega,pow_add]
    rfl
  have eq : 3*(block p+1)=4*(2^(p-2)+1) := by omega
  have od : Odd (p-2) := Nat.odd_iff.mpr (by omega)
  have dv := (OddFiveSeeds.odd_divisor_seed (b:=2) od (show u∣p-2 from pu ▸ dvd_mul_left _ _)).trans (dvd_mul_left _ 4)
  have inc := prime_divisor_orders D big h13 om u6 u5 (eq ▸ dv) scan numbers
  have card := (card_le_card inc).trans card_image_le
  have gt : billionThreshold<block p := by
    have h := Nat.pow_le_pow_right (by decide : 0<2) high
    norm_num1 at h
    change 1000000000<block p
    omega
  have rm : block p∈(block p).primeFactors := Nat.mem_primeFactors.mpr ⟨rp,dvd_rfl,rp.ne_zero⟩
  obtain ⟨root,ord⟩ := block_family D pp pa (by omega) rm gt
  have sub : insert (block p) (aboveBillion n S (block p)) ⊆ orderFamily n S p := by
    intro q hq
    exact mem_orderFamily.mpr ⟨block p,root,ord,mem_insert.mp hq⟩
  have ne : block p∉aboveBillion n S (block p) := by
    intro hm
    obtain ⟨rn,R2,rs⟩ := mem_filter.mp om
    have dv := (mem_filter.mp hm).2
    rw [simple D rp R2 (Nat.dvd_of_mem_primeFactors rn) rs,pow_one,add_comm] at dv
    exact rp.not_dvd_one ((Nat.dvd_add_right (dvd_refl _)).mp dv)
  have count := card_le_card sub
  rw [card_insert_of_notMem ne] at count
  exact (Nat.add_le_add_right card 1).trans count
end FiveSuccessorPool
#print axioms FiveSuccessorPool.prime_divisor_orders
#print axioms FiveSuccessorPool.prime_block_branch_count
