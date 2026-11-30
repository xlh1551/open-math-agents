import FiveSuccessorLayerMass
namespace FiveSuccessorCatalog
open FiveNoFive FivePrimeComplements FiveBothOrders FermatSquarefree Finset
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

private theorem coefficient {p : ℕ} (m : p∈sevenExceptions) :
    0<catalogFactor p ∧ 3*catalogFactor p*smallMultiplier p≤2^35 := by
  simp only [sevenExceptions,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem terminal_index_bound {n p q R h e : ℕ} {S T : Finset ℕ} (D : Data n S)
    (root : 3*q*R=2^p+1) (exactShift : R+1=h*∏r∈T,r)
    (qp : 0<q) (coeff : 3*q*h≤2^35) (sub : T⊆ordinary n S)
    (stop : ∀r∈T,∀u∈ordinary n S,u∣r+1 → u≤billionThreshold)
    (cap : ∀s∈insert 2 S,(shiftProduct T).factorization s≤e) : p<112025+25*e := by
  have raised : (∏r∈T,r)≤shiftProduct T := prod_le_prod' (fun r _ => Nat.le_succ r)
  have upper:=raised.trans (joint_terminal_mass D sub stop cap)
  have val : 3*q*h*(∏r∈T,r)=2^p+1+3*q := calc
    _ = 3*q*(R+1) := by rw [exactShift,Nat.mul_assoc]
    _ = _ := by rw [Nat.mul_add_one,root]
  have bound:=Nat.mul_le_mul coeff upper
  rw [val,←pow_add] at bound
  by_contra! bad
  have lower:=Nat.pow_le_pow_right (by decide : 0<2) (show 35+(111990+25*e)≤p by omega)
  omega

theorem exponent_cap_of_cubefree {S T : Finset ℕ}
    (cubes : ∀r∈T,∀s∈insert 2 S,¬s^3∣r+1) (sp : ∀s∈insert 2 S,s.Prime) :
    ∀s∈insert 2 S,(shiftProduct T).factorization s≤2*T.card := by
  intro s sm
  unfold shiftProduct
  rw [Nat.factorization_prod_apply (fun r _ => Nat.succ_ne_zero r)]
  calc _ ≤ ∑_r∈T,(2:ℕ) := by
         apply sum_le_sum
         intro r rm
         have no:=mt ((sp s sm).pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mpr (cubes r rm s sm)
         omega
       _ = _ := by simp [Nat.mul_comm]

/-- All first-generation children share one supply of small ordinary primes. With no large
grandchild, an exceptional index requires substantial repeated-prime or dyadic valuation. -/
theorem exceptional_third_generation {n p : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (m : p∈exceptional (padicValNat 2 n)) :
    ∃R∈ordinary n S,1000000000<R ∧ block p=catalogFactor p*R ∧
      let T:=aboveBillion n S R
      (∀e : ℕ,112025+25*e≤p → (∃r∈T,∃u∈ordinary n S,billionThreshold<u ∧ u∣r+1) ∨
        ∃s∈insert 2 S,e<(shiftProduct T).factorization s) ∧
      (p<112025+50*T.card ∨ (∃r∈T,∃u∈ordinary n S,billionThreshold<u ∧ u∣r+1) ∨
        ∃r∈T,∃s∈insert 2 S,s^3∣r+1) := by
  classical
  obtain ⟨R,ro,large,qr,sh,_⟩:=exceptional_child_mass D big h13 m
  obtain ⟨mem,hi,comp,few⟩:=mem_filter.mp m
  obtain ⟨pp,pa,_⟩:=Nat.mem_primeFactors.mp mem
  obtain ⟨pos,coeff⟩:=coefficient (seven_of_one_large D big h13 pp pa hi comp few)
  have root : 3*catalogFactor p*R=2^p+1 := by rw [Nat.mul_assoc,←qr,prime_block_formula pp (by omega)]
  let T:=aboveBillion n S R
  have sub : T⊆ordinary n S := fun _ hm => (mem_filter.mp (mem_filter.mp hm).1).1
  refine ⟨R,ro,large,qr,?_,?_⟩
  · intro e lower
    by_contra! deny
    have bound:=terminal_index_bound D root sh pos coeff sub (fun r rm u um div => by
      by_contra! gt
      exact deny.1 r rm u um gt div) deny.2
    omega
  · by_contra! deny
    have caps:=exponent_cap_of_cubefree deny.2.2 (fun s m => (mem_insert.mp m).elim
      (fun eq => eq ▸ Nat.prime_two) (fun hs => ((D.repeated s).mp hs).1))
    have bound:=terminal_index_bound D root sh pos coeff sub (fun r rm u um div => by
      by_contra! gt
      exact deny.2.1 r rm u um gt div) caps
    have lower : 112025+50*T.card≤p := deny.1
    change p<112025+25*(2*T.card) at bound
    omega
end FiveSuccessorCatalog
#print axioms FiveSuccessorCatalog.terminal_index_bound
#print axioms FiveSuccessorCatalog.exceptional_third_generation
