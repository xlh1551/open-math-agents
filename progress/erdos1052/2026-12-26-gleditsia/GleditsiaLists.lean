import GleditsiaNode

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem glt_inverses : ∀ p : Fin 18, Nat.Prime p.val → ∀ a : Fin p.val,
    a.val+1≠p.val → ((a.val+1)^(p.val-2)*(a.val+1))%p.val=1%p.val := by decide +kernel

theorem glt_solve (pp : p.Prime) (small : p≤17) (lt : a<p) (nz : a+1≠p)
    (link : (a+1)*(Y%p)+F ≡ (a+1)*X [MOD p]) :
    (X+p-((a+1)^(p-2)*F)%p)%p=Y%p := by
  have inv : (a+1)^(p-2)*(a+1) ≡ 1 [MOD p] :=
    glt_inverses ⟨p,by omega⟩ pp ⟨a,lt⟩ nz
  have eq := link.mul_left ((a+1)^(p-2))
  rw [mul_add,←mul_assoc,←mul_assoc] at eq
  have left := (inv.symm.mul_right (Y%p)).add (Nat.mod_modEq ((a+1)^(p-2)*F) p)
  have right := inv.mul_right X
  rw [one_mul] at left right
  have md := left.trans (eq.trans right)
  have drop : X+p ≡ X [MOD p] := by simp [Nat.ModEq]
  have cut : X+p-((a+1)^(p-2)*F)%p ≡ Y%p [MOD p] := by
    apply Nat.ModEq.add_right_cancel' (((a+1)^(p-2)*F)%p)
    have bound := Nat.mod_lt ((a+1)^(p-2)*F) pp.pos
    rw [Nat.sub_add_cancel (by omega : ((a+1)^(p-2)*F)%p≤X+p)]
    exact drop.trans md.symm
  exact cut.trans (Nat.mod_modEq Y p)

theorem glt_pairs (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 31≤t) (deep : t-1+L≤m) (bot : n=jsnBottom q m (t-1+L))
    (pp : p.Prime) (oddp : p≠2) (small : p≤17) (cy : 2^12 ≡ 1 [MOD p]) :
    ((d-1)%p,((d-1)/2^u)%p) ∈ gltPairs p (bayHeight d%60) (e%4) t L n := by
  rw [gltPairs,List.mem_filter]
  constructor
  · have lt := Nat.mod_lt (d-1) pp.pos
    have nz := glt_nonzero bad pp oddp small
    refine List.mem_map.mpr ⟨(d-1)%p,List.mem_range.mpr (by omega),?_⟩
    have pick : gltPick p (bayHeight d%60) (e%4) t L n ((d-1)%p)=((d-1)/2^u)%p := by
      unfold gltPick
      exact glt_solve pp small lt nz (glt_link bad H tp deep bot cy)
    exact congrArg (fun b => ((d-1)%p,b)) pick
  apply List.all_eq_true.mpr
  intro i hi
  exact bne_iff_ne.mpr (glt_forward bad H tp deep bot pp oddp small
    (Nat.le_of_lt_succ (List.mem_range.mp hi)))

theorem glt_trim {S : List (ℕ × ℕ)} (bad : PoppyBad e d)
    (pp : p.Prime) (oddp : p≠2) (small : p≤17)
    (mem : ((d-1)%p,((d-1)/2^u)%p) ∈ S) (i : ℕ) :
    ((d-1)%p,((d-1)/2^u)%p) ∈ gltTrim p i ((d-1)%2^i) (((d-1)/2^u)%2^i) S := by
  obtain ⟨_,_,big,_⟩ := quill_facts bad
  have sp := ulmus_small (p:=p) bad (by omega)
  simp only [gltTrim,List.mem_filter,Bool.and_eq_true,bne_iff_ne]
  exact ⟨mem,glt_keep pp oddp (saffron_avoid bad pp oddp sp i),
    glt_keep pp oddp (saffron_tail bad pp oddp sp u i)⟩

#print axioms glt_inverses
#print axioms glt_solve
#print axioms glt_pairs
#print axioms glt_trim

end FiveSeedForest
