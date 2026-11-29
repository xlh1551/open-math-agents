import Ternary764RootPaths
open Finset
namespace Ternary764

theorem sevenChain.vertices {S : Finset ℕ} {n L q : ℕ} (walk : sevenChain S L n q) :
    ∃ T : Finset ℕ, T.card=n ∧ ∀ r∈T,
      r∈S ∧ L<r ∧ r%8=7 ∧ ∃ i, Path S (i+1) q r := by
  induction n generalizing q with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨r,rm,large,res,⟨i,p⟩,rest⟩ := walk
    obtain ⟨T,sz,prop⟩ := ih rest
    have fresh : r∉T := by
      intro inT
      obtain ⟨_,_,_,j,path⟩ := prop r inT
      exact (lt_irrefl r) path.end_lt
    refine ⟨insert r T,by rw [Finset.card_insert_of_notMem fresh,sz],?_⟩
    intro s sm
    rcases Finset.mem_insert.mp sm with eq|old
    · subst s; exact ⟨rm,large,res,i,p⟩
    · obtain ⟨inS,above,seven,j,path⟩ := prop s old
      exact ⟨inS,above,seven,(j+1)+i,p.join path⟩

/-- For an arbitrary prime multiplier all prime factors of the varying quotient
are large. Across different such roots the forced marked paths are disjoint. -/
theorem quotient_multiplicity (n L V : ℕ) : ∃ P : ℕ, ∀ t p k : ℕ, p.Prime → Odd p → P<p →
    ∀ S : Finset ℕ, Completion (binarySeed t p) k S →
    n*(binarySeed t p / binarySeed t 1).primeFactors.card ≤
      ((Forest.high S).filter (L<·)).card ∨
    ∃ q ∈ (binarySeed t p / binarySeed t 1).primeFactors,
      ∃ r∈S, L<r ∧ 2^V∣r+1 ∧ ∃ j, Path S j q r := by
  classical
  obtain ⟨P,force⟩ := repeated_sevens n L V
  refine ⟨P,?_⟩
  intro t p k pp odd large S H
  let R := (binarySeed t p / binarySeed t 1).primeFactors
  by_cases alt : ∃ q∈R, ∃ r∈S, L<r ∧ 2^V∣r+1 ∧ ∃ j, Path S j q r
  · exact Or.inr alt
  left
  have paths : ∀ q∈R, ∃ T : Finset ℕ, T.card=n ∧ ∀ r∈T,
      r∈S ∧ L<r ∧ r%8=7 ∧ ∃ i, Path S (i+1) q r := by
    intro q qm
    obtain ⟨qs,_,gt⟩ := quotient_factor_large pp odd H qm
    exact (Or.resolve_right (force H q qs (large.trans gt)) (fun existsR => alt ⟨q,qm,existsR⟩)).vertices
  choose T hT using paths
  let A (q : ℕ) : Finset ℕ := if h : q∈R then T q h else ∅
  have info {q : ℕ} (qm : q∈R) : (A q).card=n ∧ ∀ r∈A q,
      r∈S ∧ L<r ∧ r%8=7 ∧ ∃ i, Path S (i+1) q r := by
    simpa only [A,dif_pos qm] using hT q qm
  have dis : (R : Set ℕ).PairwiseDisjoint A := by
    intro x xm y ym ne
    apply Finset.disjoint_left.mpr
    intro r rx ry
    obtain ⟨_,_,_,_,px⟩ := (info xm).2 r rx
    obtain ⟨_,_,_,_,py⟩ := (info ym).2 r ry
    exact ne (distinct_root_paths H (quotient_factor_large pp odd H xm).2.1
      (quotient_factor_large pp odd H ym).2.1 px py)
  have sub : R.biUnion A ⊆ (Forest.high S).filter (L<·) := by
    intro r mem
    obtain ⟨q,qm,rm⟩ := Finset.mem_biUnion.mp mem
    obtain ⟨rs,gt,res,_⟩ := (info qm).2 r rm
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨rs,by omega⟩,gt⟩
  have count := Finset.card_le_card sub
  rw [Finset.card_biUnion dis,Finset.sum_congr rfl (fun q qm => (info qm).1)] at count
  simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm,R] using count

/-- Each large quotient prime forces its own distinct large 7-mod-8 descendant,
with no alternative and no hypothesis bounding two-adic valuations. -/
theorem quotient_roots_le_sevens (L : ℕ) : ∃ P : ℕ, ∀ t p k : ℕ, p.Prime → Odd p → P<p →
    ∀ S : Finset ℕ, Completion (binarySeed t p) k S →
    (binarySeed t p / binarySeed t 1).primeFactors.card ≤ ((Forest.high S).filter (L<·)).card := by
  classical
  obtain ⟨P,force⟩ := local_seven L
  refine ⟨P,?_⟩
  intro t p k pp odd gt S H
  let R := (binarySeed t p / binarySeed t 1).primeFactors
  have witnesses : ∀ q∈R, ∃ r, r∈S ∧ L<r ∧ r%8=7 ∧ ∃ i, Path S i q r := by
    intro q qm
    obtain ⟨qs,_,pq⟩ := quotient_factor_large pp odd H qm
    exact force H q qs (gt.trans pq)
  choose f hf using witnesses
  let g (q : ℕ) := if h : q∈R then f q h else 0
  have good {q : ℕ} (qm : q∈R) : g q∈S ∧ L<g q ∧ g q%8=7 ∧ ∃ i, Path S i q (g q) := by
    simpa only [g,dif_pos qm] using hf q qm
  apply Finset.card_le_card_of_injOn g
  · intro q qm
    obtain ⟨rs,ab,res,_⟩ := good qm
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨rs,by omega⟩,ab⟩
  · intro x xm y ym eq
    obtain ⟨_,_,_,i,u⟩ := good xm
    obtain ⟨_,_,_,j,v⟩ := good ym
    rw [eq] at u
    exact distinct_root_paths H (quotient_factor_large pp odd H xm).2.1 (quotient_factor_large pp odd H ym).2.1 u v

end Ternary764
