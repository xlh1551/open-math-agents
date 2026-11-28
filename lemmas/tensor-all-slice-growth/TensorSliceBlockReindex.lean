import TensorSliceBlockJoin
import TensorSliceBlockNumeric

namespace TensorSliceBlock
open CriticalTensor

theorem reindex {A I B C O A' I' B' C' O' : Type} [Fintype I] [Fintype I'] [Fintype O] [Fintype O']
    (a : A' ≃ A) (u : I' ≃ I) (b : B' ≃ B) (c : C' ≃ C) (e : O' ≃ O)
    (f : A → I) (g : A' → I') (owners : ∀ i, u (g i)=f (a i)) (hit : Feasible B C O f) :
    Feasible B' C' O' g := by
  obtain ⟨P,D,safe,hit⟩ := hit
  let P' (t : I') : Point B' C' := ⟨(P (u t)).Y,(P (u t)).y ∘ b,
    (P (u t)).Z,(P (u t)).z ∘ c⟩
  let D' (s : O') : Old A' B' C' := ⟨(D (e s)).x ∘ a,(D (e s)).y ∘ b,(D (e s)).z ∘ c⟩
  refine ⟨P',D',fun i => by simpa [P',owners] using safe (a i),?_⟩
  intro K L R
  obtain ⟨U,V,W,v,w,S,T,hK,hL,hR⟩ := hit (fun i => K (a.symm i))
    (fun i j k => L (a.symm i) j (c.symm k)) (fun i j k => R (a.symm i) (b.symm j) k)
  refine ⟨fun i t => U (a i) (u t), fun i => V (a i),fun i => W (a i),fun i j => v (a i) (b j),
    fun i k => w (a i) (c k),fun s => S (e s),fun s => T (e s),?_,?_,?_⟩
  all_goals intro i j k
  · have h := hK (a i) j k
    rw [← u.sum_comp (fun t => U (a i) t*((P t).Y j*(P t).Z k))] at h
    simpa [P',owners] using h
  · have h := hL (a i) j (c k)
    rw [← u.sum_comp (fun t => U (a i) t*((P t).Y j*(P t).z (c k))),
      ← e.sum_comp (fun s => (D s).x (a i)*(S s j*(D s).z (c k)))] at h
    simpa [P',D',owners] using h
  · have h := hR (a i) (b j) k
    rw [← u.sum_comp (fun t => U (a i) t*((P t).y (b j)*(P t).Z k)),
      ← e.sum_comp (fun s => (D s).x (a i)*((D s).y (b j)*T s k))] at h
    simpa [P',D',owners] using h

/-- When each slice owns the point with the same index, the local equations
assemble into the original border condition using the identity matrix for X. -/
theorem to_rect {n b c r : ℕ} (hit : Feasible (Fin b) (Fin c) (Fin r) (id : Fin n → Fin n)) :
    RectBorder n b c 2 r n := by
  classical
  obtain ⟨P,D,_,hit⟩ := hit
  refine ⟨fun t i => if t=i then 1 else 0,
    fun t => Sum.elim (P t).Y (P t).y,fun t => Sum.elim (P t).Z (P t).z,
    fun t => (D t).x,fun t => (D t).y,fun t => (D t).z,?_⟩
  intro H
  obtain ⟨U,V,W,v,w,S,T,hK,hL,hR⟩ := hit (fun i j k => H i (.inl j) (.inl k))
    (fun i j k => H i (.inl j) (.inr k)) (fun i j k => H i (.inr j) (.inl k))
  refine ⟨fun t i => U i t,fun t => Sum.elim (V t) (v t),fun t => Sum.elim (W t) (w t),S,T,?_⟩
  rintro i (j|j) (k|k) cond
  · simpa [Finset.sum_add_distrib,ite_mul,add_assoc] using hK i j k
  · simpa [Finset.sum_add_distrib,ite_mul,add_assoc] using hL i j k
  · simpa [Finset.sum_add_distrib,ite_mul,add_assoc] using hR i j k
  · simp at cond

end TensorSliceBlock
#print axioms TensorSliceBlock.reindex
#print axioms TensorSliceBlock.to_rect
