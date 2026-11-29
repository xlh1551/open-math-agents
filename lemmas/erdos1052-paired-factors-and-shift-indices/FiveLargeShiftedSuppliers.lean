import FiveSeparatedOrdersFinal
import FivefoldSupplierBudget
namespace FivefoldSuppliers
open FiveNoFive FiveSuccessorPool FermatSquarefree Finset
set_option autoImplicit false
set_option maxHeartbeats 2100000

/-- A residue-3 supplier above one billion for each nontrivial squarefree divisor of the shift. -/
theorem large_supplier {n p d : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (pp : p.Prime)
    (pa : p∣padicValNat 2 n) (pr : (block p).Prime) (dm : d∈nontrivialSquarefreeDivisors ((p-2)/5)) :
    ∃q∈large (fromSource n S (block p)) billionThreshold,
       q%8=3 ∧ (orderOf (-2:ZMod q)=d ∨ orderOf (-2:ZMod q)=5*d) := by
  let u := (p-2)/5
  obtain ⟨om,shape,res,no5,_⟩ := prime_shift_profile D pp pa pr
  change p-2=5*u at shape
  have p2 := pp.two_le
  have eq : 2^p=4*2^(p-2) := by
    conv_lhs => rw [show p=2+(p-2) by omega,pow_add]
    rfl
  have form := prime_block_formula pp (by omega)
  have h : 3*(block p+1)=4*(2^(5*u)+1) := by rw [←shape];omega
  have hit : 2^(5*u)+1∣3*(block p+1) := h ▸ dvd_mul_left _ _
  obtain ⟨ne,mm⟩ := mem_erase.mp dm
  obtain ⟨dv,sq⟩ := mem_filter.mp mm
  have du := Nat.dvd_of_mem_divisors dv
  have pos := Nat.pos_of_mem_divisors dv
  have odd : Odd u := Nat.odd_iff.mpr (by change u%6=1 at res;omega)
  have absent : ¬5∣d := fun k => no5 (k.trans du)
  have cu : u.Coprime 30 :=
    ((Nat.coprime_two_right.mpr odd).mul_right (Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬3∣u by change u%6=1 at res;omega)).symm).mul_right
      (Nat.prime_five.coprime_iff_not_dvd.mpr no5).symm
  rcases FiveOrderSeparation.one_class_large D big h13 (by omega : 1<d) (cu.of_dvd_left du) (odd.of_dvd_nat du) with l|r
  · obtain ⟨q,qm,r8,ord⟩ := successor_supplier D om res no5 hit (du.trans (dvd_mul_left _ 5))
      (by omega) (by rintro rfl;exact absent dvd_rfl) sq
    exact ⟨q,mem_filter.mpr ⟨qm,l q (mem_filter.mp (mem_filter.mp qm).1).1 ord⟩,r8,Or.inl ord⟩
  · obtain ⟨q,qm,r8,ord⟩ := successor_supplier D om res no5 hit (Nat.mul_dvd_mul_left 5 du)
      (by omega) (by omega) ((Nat.squarefree_mul (Nat.prime_five.coprime_iff_not_dvd.mpr absent)).mpr ⟨Nat.prime_five.squarefree,sq⟩)
    exact ⟨q,mem_filter.mpr ⟨qm,r q (mem_filter.mp (mem_filter.mp qm).1).1 ord⟩,r8,Or.inr ord⟩

theorem large_supplier_count {n p : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (pp : p.Prime)
    (pa : p∣padicValNat 2 n) (pr : (block p).Prime) :
    (nontrivialSquarefreeDivisors ((p-2)/5)).card ≤
      (large (fromSource n S (block p)) billionThreshold).card := by
  classical
  let u := (p-2)/5
  let I := nontrivialSquarefreeDivisors u
  let T := large (fromSource n S (block p)) billionThreshold
  have no5 := (prime_shift_profile D pp pa pr).2.2.2.1
  have pick (d : ℕ) (dm : d∈I) := large_supplier D big h13 pp pa pr dm
  let f (d : ℕ) := if h:d∈I then (pick d h).choose else 0
  have spec (d : ℕ) (dm : d∈I) : f d∈T ∧ (orderOf (-2:ZMod (f d))=d ∨ orderOf (-2:ZMod (f d))=5*d) := by
    rw [show f d=(pick d dm).choose from dif_pos dm]
    exact ⟨(pick d dm).choose_spec.1,(pick d dm).choose_spec.2.2⟩
  apply card_le_card_of_injOn f (fun d dm => (spec d dm).1)
  intro d dm e em equal
  have od := (spec d dm).2
  rw [equal] at od
  have flip {x y : ℕ} (xm : x∈I) (e : x=5*y) : False := by
    exact no5 ((e ▸ dvd_mul_right 5 y).trans (Nat.dvd_of_mem_divisors (mem_filter.mp (mem_of_mem_erase xm)).1))
  rcases od with a|a <;> rcases (spec e em).2 with b|b
  · omega
  · exact (flip dm (a.symm.trans b)).elim
  · exact (flip em (b.symm.trans a)).elim
  · omega
end FivefoldSuppliers
#print axioms FivefoldSuppliers.large_supplier
#print axioms FivefoldSuppliers.large_supplier_count
