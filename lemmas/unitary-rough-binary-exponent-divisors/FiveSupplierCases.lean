import FiveFiniteSupplier

namespace FiveLeafProduct
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

private def others : List ℕ := [11,17,23,29,47]
private def candidates : Finset ℕ := {11,23,29,47,59,113,149,191,227,239,257}

private theorem finite_check : ∀ i : Fin 283, let p := i.val
    p.Prime → p≠2 → p≠5 → 3∣p+1 → ¬9∣p+1 → ¬7∣p+1 → ¬13∣p+1 →
    (others.all (fun v => decide (¬v∣p+1)))=true → p∈candidates := by decide +kernel

private theorem initial_supplier_list {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (pm : p∈simple n) (edge : 3∣p+1) (limit : p<283) : p∈candidates := by
  obtain ⟨hP,not5,E⟩ := setup h hs
  obtain ⟨s1,_,s3,_,_,s6,s7,s8⟩ := facts hP (hK5 _) E
  have seed := seed_thirteen res
  have root := s7 13 (by decide) (by decide) (by decide) seed
  have ne5 : p≠5 := by rintro rfl; exact not5 pm
  refine finite_check ⟨p,limit⟩ (hP p pm).1 (hP p pm).2 ne5 edge
    (s6 3 (by decide) (by decide) (by decide) p pm) ?_ (s8 13 (by decide) (by decide) (by decide) seed p pm) ?_
  · intro sev
    have := s3 7 (by decide) (by decide) (by decide) p pm 13 root sev (by decide)
    omega
  · apply List.all_eq_true.mpr
    intro v mem
    apply decide_eq_true
    intro dv
    have opts : ∀ v∈others, v.Prime ∧ v≠2 ∧ v≠5 ∧ 3∣v+1 := by
      intro v vm; simp [others] at vm
      rcases vm with rfl|rfl|rfl|rfl|rfl <;> decide
    obtain ⟨vp,v2,v5,ve⟩ := opts v mem
    have vm := s1 v vp v2 (by simpa using v5) p pm dv
    have eq := s3 3 (by decide) (by decide) (by decide) p pm v vm edge ve
    subst v;have small := two_mul_le (hP p pm).1 (hP p pm).2 (hP p pm).1 (hP p pm).2 dv
    have := (hP p pm).1.two_le;omega

private theorem no_257 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) : 257∉simple n := by
  intro pm
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨s1,_,s3,_,_,_,_,_⟩ := facts hP (hK5 _) E
  have a := s1 43 (by decide) (by decide) (by decide) 257 pm (by decide)
  have b := s1 11 (by decide) (by decide) (by decide) 43 a (by decide)
  have := s3 3 (by decide) (by decide) (by decide) 257 pm 11 b (by decide) (by decide)
  omega

set_option maxRecDepth 8192 in
private theorem test_113 : seedTest certificate37 (envelope 113) 0 2 37<2 := by decide +kernel

private theorem no_113 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (big : 16≤padicValNat 2 n) (large : 16≤n.factorization 5) : 113∉simple n := by
  intro mem
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,_,s3,_,_,_,_,_⟩ := facts hP (hK5 _) E
  have q37 : 37∈simple n := by
    apply force_seed h hs res big large certificate37 valid37 (envelope 113) (by decide +kernel) (by decide +kernel) (by decide : 2≤2) _ _ test_113
    · intro p pm edge
      have eq := s3 3 (by decide) (by decide) (by decide) p pm 113 mem edge (by decide)
      subst p;exact (seed_bounds (by decide +kernel : 1≤envelope 113) (by decide +kernel : envelope 113≤3/2) (by decide : 2≤2) (by decide : 2≤113)).2
    · intro p pm _;exact (hP p pm).1.two_le
  have := s3 19 (by decide) (by decide) (by decide) 113 mem 37 q37 (by decide) (by decide)
  omega

private theorem exclude_with_parent {n a K : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (big : 16≤padicValNat 2 n) (large : 16≤n.factorization 5)
    (ae : 3∣a+1) (amin : 13<a) (kl : 2≤K)
    (tl : 1≤component a*envelope K) (tu : component a*envelope K≤3/2)
    (extra : ∀ p∈simple n, a∣p+1 → K≤p)
    (cert : seedTest certificate103 (component a*envelope K) a K 103<2) : a∉simple n := by
  intro am
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,_,s3,_,_,_,_,_⟩ := facts hP (hK5 _) E
  apply no_103_when_five_two_mod_four h hs res
  apply force_seed h hs res big large certificate103 valid103 _ tl tu kl _ extra cert
  intro p pm edge
  have eq := s3 3 (by decide) (by decide) (by decide) p pm a am edge ae
  subst p
  simp only [seedWeight,if_neg (by omega : a≠3),if_neg (by omega : a≠7),if_neg (by omega : a≠13) ]
  exact min_le_right ..

private theorem parent_cutoff {n a K : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (am : a∈simple n) (ae : 3∣a+1) (amin : 13<a)
    (cert : ∀ y : Fin K, a∣y.val+1 → y.val≠2 → y.val%3=1 → ¬y.val.Prime) :
    ∀ y∈simple n, a∣y+1 → K≤y := by
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,_,s3,_,_,_,_,_⟩ := facts hP (hK5 _) E
  intro y ym dv
  by_contra! low
  have yp := hP y ym
  have twice := two_mul_le (hP a am).1 (hP a am).2 yp.1 yp.2 dv
  have oth : ¬3∣y+1 := by
    intro edge
    have := s3 3 (by decide) (by decide) (by decide) y ym a am edge ae
    omega
  have un : ¬3∣y := by
    intro by3
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three yp.1).mp by3
    omega
  have rem : y%3=1 := by omega
  exact cert ⟨y,low⟩ dv yp.2 rem yp.1

set_option maxRecDepth 8192 in
private theorem last_three (a : ℕ) (inset : a∈({191,227,239}:Finset ℕ)) :
    ∃ K : ℕ, 2≤K ∧ (∀ y : Fin K, a∣y.val+1 → y.val≠2 → y.val%3=1 → ¬y.val.Prime) ∧
      1≤component a*envelope K ∧ component a*envelope K≤3/2 ∧
      seedTest certificate103 (component a*envelope K) a K 103<2 := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at inset
  rcases inset with rfl|rfl|rfl
  · exact ⟨1909,by decide +kernel⟩
  · exact ⟨907,by decide +kernel⟩
  · exact ⟨955,by decide +kernel⟩

/-- Every candidate with both exponents at least 16 and the exponent of five
two modulo four has a unique simple supplier of three from an explicit list. -/
theorem six_suppliers {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (big : 16≤padicValNat 2 n) (large : 16≤n.factorization 5) :
    ∃ p∈({11,23,29,47,59,149}:Finset ℕ), p∈simple n ∧ 3∣p+1 ∧
      ∀ y∈simple n, 3∣y+1 → y=p := by
  obtain ⟨p,pm,edge,limit⟩ := exists_small_supplier h hs res big large
  have list := initial_supplier_list h hs res pm edge limit
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,_,s3,_,_,_,_,_⟩ := facts hP (hK5 _) E
  have excluded (z : ℕ) (zm : z∈({191,227,239}:Finset ℕ)) (ze : 3∣z+1) (hi : 13<z) : z∉simple n := by
    intro zmem
    obtain ⟨K,kl,par,tl,tu,cert⟩ := last_three z zm
    exact exclude_with_parent h hs res big large ze hi kl tl tu (parent_cutoff h hs zmem ze hi par) cert zmem
  refine ⟨p,?_,pm,edge,fun y ym yedge => s3 3 (by decide) (by decide) (by decide) y ym p pm yedge edge⟩
  simp only [candidates,Finset.mem_insert,Finset.mem_singleton] at list ⊢
  rcases list with ok|ok|ok|ok|ok|rfl|ok|rfl|rfl|rfl|rfl
  all_goals first | tauto | exact (no_113 h hs res big large pm).elim | exact (no_257 h hs pm).elim |
    exact (excluded _ (by decide) (by decide) (by decide) pm).elim

end FiveLeafProduct
