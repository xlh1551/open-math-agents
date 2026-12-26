import YulaniaBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

-- The exponent residues needed in yul_mod follow from the walk parameters.
def znbClear (l w t N : ℕ) : Bool :=
  (List.range 13).all fun D =>
    (D*(2^((2*l+t-2)%12)+N)%13 != (2^(3*w-2)+1)%13) ||
    yulSuffix N D 82 0 0 0

def znbHit (l w t k p n : ℕ) : Bool :=
  (k == t+6 && p == 2^k) ||
  (k == t+10 && n%2048 == 0 && znbClear l w t (n/2048))

theorem znb_no (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 15≤t) (deep : t+10≤m) (bot : jsnBottom q m (t+10)=2^11*N)
    (ok : znbClear (bayHeight d%60) (e%4) t N=true) : False := by
  obtain ⟨lo,res,div⟩ := nem_zero bad H deep bot
  obtain ⟨room,hp⟩ := nem_room bad H tp deep
  have six : e%6=1 := by
    obtain ⟨n,S,D,_,rfl,_⟩ := bad
    exact D.residue
  have off := H.offset
  have ux := H.ux
  have gr := H.grade
  have sc := H.scale
  have sp := H.main.split
  have lt := H.main.lt
  have ha : (2*(bayHeight d%60)+t-2)%12=(x+1)%12 := by omega
  have hb : 3*(e%4)-2=e%12 := by omega
  have eq := yul_mod H lo div ha hb
  rw [znbClear,List.all_eq_true] at ok
  have row := ok (d%13) (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,bne_iff_ne] at row
  apply yul_reach (i:=0) (s:=82) bad H lo res div room hp (by decide)
  simpa only [pow_zero,Nat.mod_one] using row.resolve_left (fun no => no eq)

theorem znb_avoid (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 30≤t)
    (i : ℕ) (deep : i≤m) : znbHit (bayHeight d%60) (e%4) t i
      (jsnTop d (bayWidth d) (bayHeight d) i) (jsnBottom q m i)=false := by
  by_contra! nope
  have hit : znbHit (bayHeight d%60) (e%4) t i
      (jsnTop d (bayWidth d) (bayHeight d) i) (jsnBottom q m i)=true := by simpa using nope
  simp only [znbHit,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hit
  rcases hit with ⟨rfl,head⟩|⟨⟨rfl,dv⟩,ok⟩
  · exact mlv_bound bad H (by omega) deep head
  apply znb_no bad H (by omega) deep _ ok
  change jsnBottom q m (t+10)=2048*(jsnBottom q m (t+10)/2048)
  omega

-- At a genuine endpoint the full q is known. Lift the suffix of d-1 alone.
def znbNode (q u i A : ℕ) : Bool :=
  let M := 2^i
  ((A+1)^2+2^u)%M == ((A+1)*q)%M &&
  (decide (3 < i) || A == 0) && lavDigit M A

def znbLift (q u : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,i,A => znbNode q u i A
  | s+1,i,A => znbNode q u i A &&
      [0,1].any fun b => znbLift q u s (i+1) (A+2^i*b)

def znbEnd (l w t k n : ℕ) : Bool :=
  oleEnd l w t k n && znbLift (n+1) (k+1-t) 82 0 0

theorem znb_node (H : EndiveRecord e d j h u g m t f x q) (le : i≤j) :
    znbNode q u i ((d-1)%2^i)=true := by
  have big := H.main.big
  have md := H.main.main.of_dvd (pow_dvd_pow 2 le)
  rw [←H.ux] at md
  have pre := (Nat.mod_modEq (d-1) (2^i)).add_right 1
  rw [Nat.sub_add_cancel (by omega : 1≤d)] at pre
  have eq := (((pre.pow 2).add_right (2^u)).trans md).trans (pre.mul_right q).symm
  have legal := H.band.legal
  have digit := lav_digit (M:=2^i) (nerine_fifteen legal) (nerine_prefix legal i)
  have base : 3 < i ∨ (d-1)%2^i=0 := by
    by_cases hi : 3 < i
    · exact Or.inl hi
    have eight := H.eight
    have div : 2^3∣d-1 := by omega
    exact Or.inr (Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 2 (by omega : i≤3)).trans div))
  simp only [znbNode,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨⟨eq,base⟩,digit⟩

theorem znb_lift (H : EndiveRecord e d j h u g m t f x q) (le : i+s≤j) :
    znbLift q u s i ((d-1)%2^i)=true := by
  induction s generalizing i with
  | zero =>
    rw [znbLift]
    exact znb_node H (by omega)
  | succ s ih =>
    rw [znbLift,Bool.and_eq_true]
    obtain ⟨b,hb,eb⟩ := lav_child (d-1) i
    refine ⟨znb_node H (by omega),List.any_eq_true.mpr ⟨b,hb,?_⟩⟩
    rw [←eb]
    exact ih (by omega)

theorem znb_end (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (hl : l=bayHeight d%60) (em : w=e%4) :
    znbEnd l w t m (jsnBottom q m m)=true := by
  have off := H.offset
  have oq := H.main.oq
  have lg := H.large
  have sp := H.main.split
  have lt := H.main.lt
  rw [znbEnd,Bool.and_eq_true]
  refine ⟨ole_end bad H hl em,?_⟩
  rw [jsnBottom,Nat.sub_self,pow_zero,Nat.div_one,Nat.sub_add_cancel (by omega : 1≤q),
    show m+1-t=u by omega]
  simpa only [pow_zero,Nat.mod_one] using znb_lift (i:=0) (s:=82) H (by omega)

#print axioms znb_no
#print axioms znb_avoid
#print axioms znb_node
#print axioms znb_lift
#print axioms znb_end

end FiveSeedForest
