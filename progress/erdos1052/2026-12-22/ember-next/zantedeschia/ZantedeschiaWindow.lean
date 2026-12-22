import ZantedeschiaScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

section
variable {S : Finset ℕ}

def ztWindow (S : Finset ℕ) (U G : ℕ) := S.filter fun i => U≤ i ∧ i<7*G

def ztPool (B E : Finset ℕ) (H : ℕ) := E ∪ (B.erase H).image (H - ·)

theorem zt_pool {B : Finset ℕ} (hb : H ∈ B) (E : Finset ℕ) : (ztPool B E H).card+1≤B.card+E.card := by
  unfold ztPool
  have := card_union_le E ((B.erase H).image (H - ·))
  have le : ((B.erase H).image (H - ·)).card≤(B.erase H).card := card_image_le
  rw [card_erase_of_mem hb] at le
  have := card_pos.mpr (show B.Nonempty from ⟨_,hb⟩)
  omega

theorem zt_reach (need : YaLocal L R S) (hg : H ∈ S) (hu : U≤H) (sm : 2*V≤G)
    (gh : G≤H) (high : H<6*G) (stop : 7*G≤L)
    (pre : ∀ i ∈ S, i<H → i+U≤H) (lo : R≤T) (lt : 3*T≤G) :
    ZtDistance (ztPool (ztWindow S U G) (ztWindow S V G) H) T := by
  rcases need H hg T lo (by omega) (by omega) with ⟨x,hx,xl,xh⟩|⟨i,hi,j,hj,il,jl,xl,xh⟩
  · have a : H ∈ ztWindow S V G := mem_filter.mpr ⟨hg,by omega,by omega⟩
    have b : x ∈ ztWindow S V G := mem_filter.mpr ⟨hx,by omega,by omega⟩
    exact ⟨H,mem_union_left _ a,x,mem_union_left _ b,xl,xh⟩
  have a : i ∈ ztWindow S U G :=
    mem_filter.mpr ⟨hi,by have := pre j hj jl;omega,by omega⟩
  have b : j ∈ ztWindow S U G :=
    mem_filter.mpr ⟨hj,by have := pre i hi il;omega,by omega⟩
  by_cases ge : V≤ i
  · have a' : i ∈ ztWindow S V G := mem_filter.mpr ⟨hi,ge,by omega⟩
    exact ⟨H-j,mem_union_right _ (mem_image.mpr ⟨j,mem_erase.mpr ⟨jl.ne,b⟩,rfl⟩),i,mem_union_left _ a',by omega,by omega⟩
  have b' : j ∈ ztWindow S V G := mem_filter.mpr ⟨hj,by omega,by omega⟩
  exact ⟨H-i,mem_union_right _ (mem_image.mpr ⟨i,mem_erase.mpr ⟨il.ne,a⟩,rfl⟩),j,mem_union_left _ b',by omega,by omega⟩

theorem zt_window (pos : 0<R) (need : YaLocal L R S) (hg : H ∈ S) (hu : U≤H) (sm : 2*V≤G)
    (gh : G≤H) (high : H<6*G) (stop : 7*G≤L)
    (pre : ∀ i ∈ S, i<H → i+U≤H) (scale : G=ztScale R k) :
    k+2≤(ztWindow S U G).card+(ztWindow S V G).card := by
  have all : ∀ i ∈ range k, ZtDistance (ztPool (ztWindow S U G) (ztWindow S V G) H) (ztScale R i) := by
    intro i hi
    have step := zt_separate R (mem_range.mp hi)
    have small : R≤ztScale R i := by simpa [ztScale] using zt_mono R (Nat.zero_le i)
    exact zt_reach need hg hu sm gh high stop pre small (by omega)
  have a : H ∈ ztWindow S U G := mem_filter.mpr ⟨hg,hu,by omega⟩
  have h' : H ∈ ztWindow S V G := mem_filter.mpr ⟨hg,by omega,by omega⟩
  have live : (ztPool (ztWindow S U G) (ztWindow S V G) H).Nonempty := ⟨_,mem_union_left _ h'⟩
  have le := zt_count pos all live
  rw [card_range] at le
  have := zt_pool a (ztWindow S V G)
  omega
end

section
variable {S : Finset ℕ}

theorem zt_empty (G : ℕ) (len : S.card<M) :
    ∃ i<M, ∀ x ∈ S, ¬(G+i*U≤x ∧ x<G+(i+1)*U) := by
  by_contra! no
  choose! x mem low high using no
  have inc (i j : ℕ) (hi : i<M) (hj : j<M) (ij : i<j) : x i<x j := by
    have := Nat.mul_le_mul_right U (show i+1≤j from ij)
    have := high i hi
    have := low j hj
    omega
  have le : (range M).card≤S.card := by
    apply card_le_card_of_injOn x (fun _ hi => mem _ (mem_range.mp hi))
    intro i hi j hj eq
    have il := mem_range.mp hi
    have jl := mem_range.mp hj
    rcases lt_trichotomy i j with lt|same|gt
    · exact ((inc _ _ il jl lt).ne eq).elim
    · exact same
    exact ((inc _ _ jl il gt).ne eq.symm).elim
  rw [card_range] at le
  omega

theorem zt_gap (mid : YaMiddle L R S) (room : R≤G) (stop : 7*G≤L)
    (vg : V≤G) (len : (ztWindow S (max U V) G).card<M) (width : M*U≤G) :
    ∃ H ∈ S, G≤H ∧ H<6*G ∧ ∀ i ∈ S, i<H → i+U≤H := by
  obtain ⟨i,il,free⟩ := zt_empty (U:=U) G len
  obtain ⟨x,hx,xl,xh⟩ := mid G room (by omega)
  let P := S.filter fun y => G+(i+1)*U≤y
  have low : (i+1)*U≤G := (Nat.mul_le_mul_right U il).trans width
  have xp : x ∈ P := mem_filter.mpr ⟨hx,by omega⟩
  have ne : P.Nonempty := ⟨x,xp⟩
  obtain ⟨mem,ge⟩ := mem_filter.mp (P.min'_mem ne)
  refine ⟨P.min' ne,mem,by omega,(P.min'_le _ xp).trans_lt xh,?_⟩
  intro j hj lt
  have early : j<G+(i+1)*U := by
    by_contra! late
    exact (not_lt_of_ge (P.min'_le _ (mem_filter.mpr ⟨hj,late⟩))) lt
  have mu := Nat.mul_le_mul_right U (by omega : 1≤M)
  rw [one_mul] at mu
  rw [Nat.add_mul,one_mul] at ge early low
  by_cases ju : j<max U V
  · omega
  have empty := free j (mem_filter.mpr ⟨hj,by omega,by omega⟩)
  rw [Nat.add_mul,one_mul] at empty
  omega
end

#print axioms zt_pool
#print axioms zt_reach
#print axioms zt_window
#print axioms zt_empty
#print axioms zt_gap

end FiveSeedForest
