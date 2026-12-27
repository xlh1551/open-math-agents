import AlliumNormAdditive

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

section Slopes

variable {K : Type*} [Field K] {a b t u : K}

def alnSlope (a b t : K) : K := (2*a+b)+(a+2*b)*t

theorem aln_tangent (three : (3:K)≠0) (nb : b≠0)
    (ht : alnSlope a b t=0) (hu : alnSlope a b u=0) : t=u := by
  unfold alnSlope at ht hu
  have lin : a+2*b≠0 := by
    intro bad
    have vanish : 3*b=0 := by linear_combination (2+t)*bad-ht
    exact mul_ne_zero three nb vanish
  exact mul_left_cancel₀ lin (add_left_cancel (ht.trans hu.symm))

theorem aln_two {S : Finset K} (roots : ∀ t∈S,t^2+t+1=0) : S.card≤2 := by
  by_cases ex : S.Nonempty
  · obtain ⟨a,ha⟩ := ex
    have small : S⊆{a,-a-1} := by
      intro b hb
      rw [mem_insert,mem_singleton]
      have eq : (b-a)*(b+a+1)=0 := by linear_combination roots b hb-roots a ha
      rcases mul_eq_zero.mp eq with one|two
      · exact Or.inl (sub_eq_zero.mp one)
      · right
        linear_combination two
    exact (card_le_card small).trans card_le_two
  rw [not_nonempty_iff_eq_empty.mp ex,card_empty]
  omega

theorem aln_slopes [Fintype K] (three : (3:K)≠0) (nb : b≠0) (a : K) :
    ∃ S : Finset K, S.card=Fintype.card K-3 ∧
      ∀ t∈S, t^2+t+1≠0 ∧ alnSlope a b t≠0 := by
  let A := univ.filter (fun t : K => t^2+t+1=0)
  let B := univ.filter (fun t : K => alnSlope a b t=0)
  have ra : A.card≤2 := aln_two fun _ h => (mem_filter.mp h).2
  have rb : B.card≤1 := card_le_one.mpr fun _ h _ k =>
    aln_tangent three nb (mem_filter.mp h).2 (mem_filter.mp k).2
  have cost := card_union_le A B
  have size : Fintype.card K-3≤(univ \ (A∪B)).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  obtain ⟨S,sub,card⟩ := exists_subset_card_eq size
  refine ⟨S,card,?_⟩
  intro t ht
  have ok := (mem_sdiff.mp (sub ht)).2
  exact ⟨fun h => ok (mem_union_left _ (mem_filter.mpr ⟨mem_univ t,h⟩)),
    fun h => ok (mem_union_right _ (mem_filter.mpr ⟨mem_univ t,h⟩))⟩

-- Second intersection of the line through (a,b) in direction (1,t).
def alnStep (a b t : K) : K := alnSlope a b t/(t^2+t+1)

def alnPoint (a b t : K) : K×K := (a-alnStep a b t,b-t*alnStep a b t)

theorem aln_point (a b : K) (nt : t^2+t+1≠0) :
    (alnPoint a b t).1^2+(alnPoint a b t).1*(alnPoint a b t).2+
      (alnPoint a b t).2^2=a^2+a*b+b^2 := by
  have line : alnStep a b t*(t^2+t+1)=alnSlope a b t := div_mul_cancel₀ _ nt
  unfold alnSlope at line
  simp only [alnPoint]
  linear_combination alnStep a b t*line

theorem aln_inj (den : t^2+t+1≠0) (num : alnSlope a b t≠0)
    (eq : alnPoint a b t=alnPoint a b u) : t=u := by
  have x : a-alnStep a b t=a-alnStep a b u := congrArg Prod.fst eq
  have y : b-t*alnStep a b t=b-u*alnStep a b u := congrArg Prod.snd eq
  have same : alnStep a b t=alnStep a b u := by linear_combination -x
  rw [←same] at y
  have nz : alnStep a b t≠0 := div_ne_zero num den
  apply mul_right_cancel₀ nz
  linear_combination -y

end Slopes

theorem aln_conic {p : ℕ} (pp : p.Prime) (large : 3<p)
    (r : ZMod p) (nz : r≠0) :
    ∃ S : Finset (ZMod p×ZMod p), S.card=p-3 ∧
      ∀ z∈S, z.1^2+z.1*z.2+z.2^2=r := by
  let : Fact p.Prime := ⟨pp⟩
  have three : (3:ZMod p)≠0 := by
    have h : ((3:ℕ):ZMod p)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) large)
    simpa using h
  obtain ⟨a,b,nb,eq⟩ := ags_form pp large r nz
  obtain ⟨S,card,ok⟩ := aln_slopes three nb a
  have inj : Set.InjOn (alnPoint a b) (↑S) := fun t ht _ _ h =>
    aln_inj (ok t ht).1 (ok t ht).2 h
  refine ⟨S.image (alnPoint a b),?_,?_⟩
  · rw [card_image_of_injOn inj,card,ZMod.card]
  intro z hz
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
  exact (aln_point a b (ok t ht).1).trans eq

#print axioms aln_tangent
#print axioms aln_two
#print axioms aln_slopes
#print axioms aln_point
#print axioms aln_inj
#print axioms aln_conic

end FiveSeedForest
