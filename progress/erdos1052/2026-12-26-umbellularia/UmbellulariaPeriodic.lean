import UmbellulariaResidues

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def umbLongNode (extra : Bool) (l E T i r : ℕ) : Bool :=
  endiveDigit (endiveDiff (2^(T+1+i)) (r+1)) &&
  endiveDigit (endiveDiff (umbMix l T i r) (umbSub E i)) &&
  ([7,11,13,31,41,61,151].all fun p => !((2^(T+1+i)+r)%p == 2^(l+(T+1+i))%p)) &&
  !((umbMix l T i r+1)%11 == umbSub E i%11) &&
  !((umbMix l T i r+1)%13 == umbSub E i%13) &&
  (!extra || !((umbMix l T i r+1)%61 == umbSub E i%61))

def umbLong (extra : Bool) (l E T : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, i, r => umbLongNode extra l E T i r
  | n+1, i, r => umbLongNode extra l E T i r &&
      [0,1].any fun b => umbLong extra l E T n (i+1) (2*r+b)

theorem umb_long_node {extra : Bool} (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 25≤t) (head : jsnTop d (bayWidth d) (bayHeight d) (t-2)=2^(t-2))
    (hl : l=bayHeight d%60) (em : E=e%60) (rt : T=(t-2)%60)
    (dv : 143∣d-1) (more : extra=true → 61∣d-1)
    (deep : t+i≤m) (room : i+4≤t)
    (top : jsnTop d (bayWidth d) (bayHeight d) (t+i-1)=2^(t+i-1)+r) :
    umbLongNode extra l E T i r=true := by
  have large := H.large
  obtain ⟨part,bot⟩ := umb_parts bad H tp head deep room top
  have front := umb_front tp (p:=15) (by decide) rt i
  rw [←part] at front
  have d15 := Nat.dvd_of_mod_eq_zero (nerine_fifteen H.band.legal)
  have low := umb_rlow H tp hl em rt deep bot d15 (by decide)
  simp only [umbLongNode,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',beq_eq_false_iff_ne]
  refine ⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · rw [endive_diff front]
    exact pav_digit bad H (by omega) (by omega)
  · rw [endive_diff low]
    exact endive_digit H.band.legal (m-(t+i))
  · intro p pp
    have test : p.Prime ∧ p≠2 ∧ p≤151 ∧ 2^60 ≡ 1 [MOD p] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at pp
      rcases pp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have bound := test.2.2.1
    exact umb_rhigh bad H tp hl rt deep top test.1 test.2.1 (by omega) test.2.2.2
  · exact umb_guard (p:=11) bad H tp hl em rt deep bot (by decide) (by decide) (by omega)
      ((show 11∣143 by decide).trans dv) (by decide)
  · exact umb_guard (p:=13) bad H tp hl em rt deep bot (by decide) (by decide) (by omega)
      ((show 13∣143 by decide).trans dv) (by decide)
  · cases extra
    · exact Or.inl rfl
    exact Or.inr (umb_guard (p:=61) bad H tp hl em rt deep bot (by decide) (by decide)
      (by omega) (more rfl) (by decide))

theorem umb_long_walk {extra : Bool} (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 25≤t) (head : jsnTop d (bayWidth d) (bayHeight d) (t-2)=2^(t-2))
    (hl : l=bayHeight d%60) (em : E=e%60) (rt : T=(t-2)%60)
    (dv : 143∣d-1) (more : extra=true → 61∣d-1)
    (deep : t+i+n≤m) (room : i+n+4≤t)
    (top : jsnTop d (bayWidth d) (bayHeight d) (t+i-1)=2^(t+i-1)+r) :
    umbLong extra l E T n i r=true := by
  induction n generalizing i r with
  | zero =>
    rw [umbLong]
    exact umb_long_node (extra:=extra) (i:=i) (r:=r) bad H tp head hl em rt dv more deep room top
  | succ n ih =>
    rw [umbLong,Bool.and_eq_true]
    refine ⟨umb_long_node (extra:=extra) (i:=i) (r:=r) bad H tp head hl em rt dv more (by omega) (by omega) top,?_⟩
    have fit := (nym_data bad H).2.1
    obtain ⟨b,bb,eq⟩ := jsn_child (y:=2^bayWidth d-d)
      (show t+i-1+1≤bayWidth d-bayHeight d by omega)
    change jsnTop d (bayWidth d) (bayHeight d) (t+i-1+1)=
      2*jsnTop d (bayWidth d) (bayHeight d) (t+i-1)+b at eq
    refine List.any_eq_true.mpr ⟨b,bb,ih (i:=i+1) (r:=2*r+b) (by omega) (by omega) ?_⟩
    rw [show t+(i+1)-1=t+i-1+1 by omega,eq,top,pow_succ' 2 (t+i-1)]
    omega

theorem umb_periodic {extra : Bool} (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 25≤t) (tr : t%4=2) (er : e%4=3)
    (head : jsnTop d (bayWidth d) (bayHeight d) (t-2)=2^(t-2))
    (hl : l=bayHeight d%60) (em : E=e%60) (rt : T=(t-2)%60)
    (room : n+4≤t) (huge : extra=true → 120≤t) :
    umbLong extra l E T n 0 1=true := by
  obtain ⟨top,deep⟩ := trd_top bad H tp tr head
  have ok : t+0+n≤m := by clear top head er tr huge; omega
  have enough : 0+n+4≤t := by rwa [zero_add]
  have primes := trd_primes bad H tp tr er head
  have more : extra=true → 61∣d-1 := fun h => (primes.2.2 (huge h)).2
  exact umb_long_walk (n:=n) (i:=0) (r:=1) (extra:=extra) bad H tp head hl em rt primes.2.1 more ok enough top

#print axioms umb_long_node
#print axioms umb_long_walk
#print axioms umb_periodic

end FiveSeedForest
