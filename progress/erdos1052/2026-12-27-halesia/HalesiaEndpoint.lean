import HalesiaSquare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

-- The square case at g=105 only needs w=1 and the two launches k=38,39.
def hlsFixed (l k p : ℕ) : Bool :=
  decide (38≤k) &&
  decide (2^((k+1)/2)*p<(2^((k+1)/2+1)-1)*2^k) &&
  gltReady k p && [0,1].any fun b =>
    gltTry k p 1 b && hlsWalk l 1 (k+1) (hlsLength (k+1)) k p (p^2/2^(k+2)+b)

def hlsStem (l : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,k,p => oleHigh l k p && hlsFixed l k p
  | s+1,k,p => oleHigh l k p && (hlsFixed l k p ||
      (hlsTop k p).any fun i => hlsStem l s (k+1) (2*p+i))

theorem hls_fixed (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (hl : l=bayHeight d%60)
    (avoid : ∀ i, i≤m → znbHit l (e%4) t i (jsnTop d (bayWidth d) (bayHeight d) i) (jsnBottom q m i)=false)
    (em : e%4=1) (tp : 39≤t) (eq : k+1=t) :
    hlsFixed l k (jsnTop d (bayWidth d) (bayHeight d) k)=true := by
  have off := H.offset
  have deep : k≤m := by omega
  have fit := deep.trans (nym_data bad H).2.1
  have ew : e%4∈[1,3] := by simp [em]
  obtain ⟨b,hb,bot⟩ := ole_pair H (by omega : 2≤k) fit deep
  obtain ⟨ready,allow⟩ := glt_gate H (by omega) eq ew hb bot
  rw [em] at allow
  simp only [hlsFixed,eq,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨by omega,xct_cap fit (rll_cut bad H (by omega))⟩,ready⟩,
    List.any_eq_true.mpr ⟨b,hb,?_⟩⟩
  rw [Bool.and_eq_true]
  refine ⟨allow,?_⟩
  rw [←bot]
  exact hls_walk bad H hl em.symm avoid (by omega) deep (by omega) (hlsLength t) (by omega) (by omega)

theorem hls_stem (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (hl : l=bayHeight d%60)
    (avoid : ∀ i, i≤m → znbHit l (e%4) t i (jsnTop d (bayWidth d) (bayHeight d) i) (jsnBottom q m i)=false)
    (em : e%4=1) (tp : 39≤t) (start : 2≤k) (lt : k<t) (s : ℕ) (le : t≤k+s+1) :
    hlsStem l s k (jsnTop d (bayWidth d) (bayHeight d) k)=true := by
  have off := H.offset
  induction s generalizing k with
  | zero =>
    rw [hlsStem,Bool.and_eq_true]
    exact ⟨ole_high bad H hl start (by omega),hls_fixed bad H hl avoid em tp (by omega)⟩
  | succ s ih =>
    rw [hlsStem,Bool.and_eq_true,Bool.or_eq_true]
    refine ⟨ole_high bad H hl start (by omega),?_⟩
    by_cases eq : k+1=t
    · exact Or.inl (hls_fixed bad H hl avoid em tp eq)
    obtain ⟨i,ii,pi⟩ := hls_top bad H start (by omega : k+1≤m)
    refine Or.inr (List.any_eq_true.mpr ⟨i,ii,?_⟩)
    have step := ih (k:=k+1) (by omega) (by omega) (by omega)
    rwa [pi] at step

set_option maxHeartbeats 48000000

theorem hls_17_4 : hlsStem 17 37 2 4=false := by decide +kernel
theorem hls_17_5 : hlsStem 17 37 2 5=false := by decide +kernel
theorem hls_17_6 : hlsStem 17 37 2 6=false := by decide +kernel
theorem hls_17_7 : hlsStem 17 37 2 7=false := by decide +kernel

theorem hls_no105 (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (hl : bayHeight d%60=17) (em : e%4=1) (pair : t=40 ∨ t=39) : False := by
  obtain ⟨lo,hi,_⟩ := yus_seed H
  have path := hls_stem bad H rfl (znb_avoid bad H (by omega)) em (by omega)
    (le_refl 2) (by omega) 37 (by omega)
  rw [hl] at path
  have hit : jsnTop d (bayWidth d) (bayHeight d) 2=4 ∨
      jsnTop d (bayWidth d) (bayHeight d) 2=5 ∨
      jsnTop d (bayWidth d) (bayHeight d) 2=6 ∨
      jsnTop d (bayWidth d) (bayHeight d) 2=7 := by omega
  rcases hit with he|he|he|he
  · rw [he,hls_17_4] at path
    contradiction
  · rw [he,hls_17_5] at path
    contradiction
  · rw [he,hls_17_6] at path
    contradiction
  · rw [he,hls_17_7] at path
    contradiction

#print axioms hls_fixed
#print axioms hls_stem
#print axioms hls_17_4
#print axioms hls_17_5
#print axioms hls_17_6
#print axioms hls_17_7
#print axioms hls_no105

end FiveSeedForest
