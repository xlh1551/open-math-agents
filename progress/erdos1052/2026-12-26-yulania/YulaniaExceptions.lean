import XanthocerasBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

-- At m=29, t=27, the two suffixes in nem_mod overlap with a shift of three bits.
theorem yul_endpoint (_bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (ht : t=27) (hm : m=29) (bot : jsnBottom q m m=528905288) : False := by
  have off := H.offset
  have hu : u=3 := by omega
  simp only [jsnBottom,Nat.sub_self,pow_zero,Nat.div_one] at bot
  have lo : (q-1)/2^u=66113161 := by rw [bot,hu];decide
  have room := H.room
  have large := H.large
  have test := nem_mod H lo (by omega : 5≤x+1) (by omega)
  rw [hu] at test
  have legal := H.band.legal
  have digit := lav_digit (M:=2^8) (nerine_fifteen legal) (nerine_prefix legal 8)
  have table : ∀ a : Fin 256, a.val%8=0 → lavDigit 256 a.val=true →
      ((a.val%32+1)*(32+66113161-a.val/8))%32≠1 := by decide +kernel
  have eight := H.eight
  have mult : (d-1)%256%8=0 := by omega
  refine table ⟨(d-1)%256,by omega⟩ mult digit ?_
  change (((d-1)%256%32+1)*(32+66113161-(d-1)%256/8))%32=1
  rw [Nat.mod_mod_of_dvd _ (by decide : 32∣256),show (d-1)%256/8=(d-1)/8%32 by omega]
  exact test

-- Keep both tests on the shifted suffix. Use 13 for the test on d itself.
def yulNode (N D i A B : ℕ) : Bool :=
  let M := 2^i
  ((A+1)*(M+N-B)%M == 1%M) && (decide (3 < i) || A == 0) &&
  lavDigit M A && lavDigit M B &&
  ((M-B)%11 != 0) && ((M-B)%13 != 0) && ((M-1-A+D)%13 != 0)

def yulSuffix (N D : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,i,A,B => !yulNode N D i A B
  | s+1,i,A,B => !yulNode N D i A B || [0,1].all fun b => [0,1].all fun c =>
      yulSuffix N D s (i+1) (A+2^i*b) (B+2^i*c)

theorem yul_node (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (lo : (q-1)/2^u=N) (res : (d-1)/2^u%15=0) (div : 143∣(d-1)/2^u)
    (room : 82≤x+1) (hp : 4≤bayHeight d) (le : i≤82) :
    yulNode N (d%13) i ((d-1)%2^i) (((d-1)/2^u)%2^i)=true := by
  have old := nem_node bad H lo res div room hp le
  obtain ⟨_,x13⟩ := nem_avoid (p:=13) bad H.main.big hp div (by decide) (by decide)
    (by decide) (by decide) i
  simp only [nemNode,yulNode,Bool.and_eq_true,bne_iff_ne,ne_eq] at old ⊢
  simp only [Nat.dvd_iff_mod_eq_zero] at x13
  exact ⟨old.1,x13⟩

theorem yul_reach (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (lo : (q-1)/2^u=N) (res : (d-1)/2^u%15=0) (div : 143∣(d-1)/2^u)
    (room : 82≤x+1) (hp : 4≤bayHeight d) (le : i+s≤82)
    (ok : yulSuffix N (d%13) s i ((d-1)%2^i) (((d-1)/2^u)%2^i)=true) : False := by
  induction s generalizing i with
  | zero =>
    rw [yulSuffix,yul_node bad H lo res div room hp (by omega)] at ok
    contradiction
  | succ s ih =>
    rw [yulSuffix,yul_node bad H lo res div room hp (by omega)] at ok
    simp only [Bool.not_true,Bool.false_or,List.all_eq_true] at ok
    obtain ⟨b,hb,eb⟩ := lav_child (d-1) i
    obtain ⟨c,hc,ec⟩ := lav_child ((d-1)/2^u) i
    apply ih (i:=i+1) (by omega)
    rw [eb,ec]
    exact ok b hb c hc

-- A reusable restriction on the starting residue for the mod 13 suffix tree.
theorem yul_mod (H : EndiveRecord e d j h u g m t f x q)
    (lo : (q-1)/2^u=N) (div : 143∣(d-1)/2^u)
    (ha : a=(x+1)%12) (hb : b=e%12) :
    d%13*(2^a+N) ≡ 2^b+1 [MOD 13] := by
  have z := Nat.mod_eq_zero_of_dvd (dvd_trans (show 13∣143 by decide) div)
  have cyc : 2^12 ≡ 1 [MOD 13] := by decide
  have xp := wei_reduce cyc ha
  have ep := wei_reduce cyc hb
  have rel := cms_shift H
  rw [lo] at rel
  have fm : f ≡ 2^a+N [MOD 13] := by
    unfold Nat.ModEq at xp ⊢
    omega
  refine ((Nat.mod_modEq d 13).mul_right (2^a+N)).trans ((fm.symm.mul_left d).trans ?_)
  rw [H.main.df]
  exact ep.add_right 1

theorem yul_clear_62980096 : yulSuffix 62980096 5 29 0 0 0=true := by decide +kernel
theorem yul_clear_67092481 : yulSuffix 67092481 10 2 0 0 0=true := by decide +kernel

theorem yul_exception (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (ht : t=27) (hw : e%4=3) (hl : bayHeight d%60%12=1) (deep : t+10≤m)
    (bot : jsnBottom q m (t+10)=2^11*N) (hn : N=62980096 ∨ N=67092481) : False := by
  obtain ⟨lo,res,div⟩ := nem_zero bad H deep bot
  obtain ⟨room,hp⟩ := nem_room bad H (by omega) deep
  have six : e%6=1 := by
    obtain ⟨n,S,D,_,rfl,_⟩ := bad
    exact D.residue
  have off := H.offset
  have ux := H.ux
  have gr := H.grade
  have sc := H.scale
  have sp := H.main.split
  have lt := H.main.lt
  have eq := yul_mod H lo div (by omega : 3=(x+1)%12) (by omega : 7=e%12)
  have table : ∀ D : Fin 13,
      (D.val*(2^3+62980096)%13=12 → D.val=5) ∧
      (D.val*(2^3+67092481)%13=12 → D.val=10) := by decide +kernel
  have row := table ⟨d%13,by omega⟩
  rcases hn with rfl|rfl
  · have h5 : d%13=5 := row.1 eq
    apply yul_reach (s:=29) (i:=0) bad H lo res div room hp (by decide)
    simpa only [h5,pow_zero,Nat.mod_one] using yul_clear_62980096
  have h10 : d%13=10 := row.2 eq
  apply yul_reach (s:=2) (i:=0) bad H lo res div room hp (by decide)
  simpa only [h10,pow_zero,Nat.mod_one] using yul_clear_67092481

#print axioms yul_endpoint
#print axioms yul_node
#print axioms yul_reach
#print axioms yul_mod
#print axioms yul_clear_62980096
#print axioms yul_clear_67092481
#print axioms yul_exception

end FiveSeedForest
