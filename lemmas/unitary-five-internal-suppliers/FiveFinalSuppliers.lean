import FiveSupplierCases

namespace FiveLeafProduct
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

private def fixedRows : List WeightRow := [
  ⟨19, 109705098, 49⟩,
  ⟨31, 105155064, 109⟩,
  ⟨37, 104219843, 137⟩,
  ⟨61, 101868968, 887⟩,
  ⟨73, 101477215, 1890⟩,
  ⟨79, 102285500, 200⟩,
  ⟨127, 100850036, 3220⟩,
  ⟨149, 100741826, 2850⟩,
  ⟨157, 101006931, 546⟩,
  ⟨199, 100766676, 762⟩,
  ⟨313, 100367646, 4168⟩,
  ⟨397, 100262842, 18308⟩,
  ⟨487, 100225920, 9739⟩,
  ⟨499, 100354293, 1304⟩,
  ⟨997, 100153584, 3759⟩,
  ⟨1249, 100088078, 24978⟩,
  ⟨1279, 100141803, 3148⟩,
  ⟨1459, 100105901, 5358⟩,
  ⟨1489, 100070213, 65537⟩,
  ⟨1993, 100053229, 65535⟩,
  ⟨1999, 100062465, 16087⟩,
  ⟨2383, 100046163, 47651⟩,
  ⟨2503, 100048003, 24853⟩,
  ⟨2539, 100062145, 8793⟩,
  ⟨2557, 100063567, 8182⟩,
  ⟨2917, 100037335, 65529⟩,
  ⟨4999, 100023057, 65524⟩,
  ⟨5077, 100022750, 65517⟩,
  ⟨5113, 100024449, 40901⟩,
  ⟨5119, 100022588, 65525⟩,
  ⟨8191, 100021367, 21842⟩,
  ⟨12703, 100010925, 65519⟩,
  ⟨12799, 100010866, 65518⟩,
  ⟨15991, 100012433, 32369⟩,
  ⟨16381, 100009157, 65528⟩,
  ⟨20023, 100008047, 65520⟩,
  ⟨20479, 100007935, 65537⟩,
  ⟨31981, 100006179, 65531⟩]

private def cost := sparseWeight fixedRows 149

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem checked149 : validRows fixedRows 103=true ∧ 1≤cost ∧ cost≤3/2 ∧
    seedTest fixedRows cost 0 2 103<2 := by decide +kernel

theorem exclude_supplier_149 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (big : 16≤padicValNat 2 n) (large : 16≤n.factorization 5) : 149∉simple n := by
  intro am
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,_,s3,_,_,_,_,_⟩ := facts hP (hK5 _) E
  obtain ⟨table,tl,tu,num⟩ := checked149
  apply no_103_when_five_two_mod_four h hs res
  apply force_seed h hs res big large fixedRows table cost tl tu (by decide : 2≤2) _ _ num
  · intro p pm edge
    have eq := s3 3 (by decide) (by decide) (by decide) p pm 149 am edge (by decide)
    subst p;simp [seedWeight,cost]
  · intro p pm _;exact (hP p pm).1.two_le

theorem five_suppliers {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (big : 16≤padicValNat 2 n) (large : 16≤n.factorization 5) :
    ∃ p∈({11,23,29,47,59}:Finset ℕ), p∈simple n ∧ 3∣p+1 ∧
      ∀ y∈simple n, 3∣y+1 → y=p := by
  obtain ⟨p,pin,pm,edge,only⟩ := six_suppliers h hs res big large
  refine ⟨p,?_,pm,edge,only⟩
  have ne : p≠149 := fun eq => exclude_supplier_149 h hs res big large (eq ▸ pm)
  simp only [Finset.mem_insert,Finset.mem_singleton] at pin ⊢
  tauto

end FiveLeafProduct
