import NemesiaZero

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nem_avoid (bad : PoppyBad e d) (big : 1<d) (hp : 4≤bayHeight d)
    (dv : 143∣(d-1)/2^u) (pr : p.Prime) (oddp : p≠2) (small : p≤13)
    (dvd : p∣143) (i : ℕ) :
    (¬p∣2^i-((d-1)/2^u)%2^i) ∧ ¬p∣2^i-1-(d-1)%2^i+d%p := by
  have pow := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hp
  have size : p<2^bayHeight d-1 := by omega
  have pos : 0<(2:ℕ)^i := by positivity
  constructor
  · intro div
    have total := dvd_add (dvd.trans dv) div
    have mod := Nat.mod_add_div ((d-1)/2^u) (2^i)
    have lt := Nat.mod_lt ((d-1)/2^u) pos
    rw [show (d-1)/2^u+(2^i-((d-1)/2^u)%2^i)=2^i*(((d-1)/2^u)/2^i+1) by
      rw [Nat.mul_succ];omega] at total
    exact saffron_tail bad pr oddp size u i ((pr.dvd_mul.mp total).resolve_left (lav_nopow pr oddp i))
  intro div
  have eq := (Nat.mod_modEq d p).symm.add_left (2^i-1-(d-1)%2^i)
  have mod := Nat.mod_add_div (d-1) (2^i)
  have lt := Nat.mod_lt (d-1) pos
  have hit := Nat.modEq_zero_iff_dvd.mp (eq.trans div.modEq_zero_nat)
  rw [show 2^i-1-(d-1)%2^i+d=2^i*((d-1)/2^i+1) by rw [Nat.mul_succ];omega] at hit
  exact saffron_avoid bad pr oddp size i ((pr.dvd_mul.mp hit).resolve_left (lav_nopow pr oddp i))

theorem nem_node (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (lo : (q-1)/2^u=N) (res : (d-1)/2^u%15=0) (div : 143∣(d-1)/2^u)
    (room : 82≤x+1) (hp : 4≤bayHeight d) (le : i≤82) :
    nemNode N (d%11) i ((d-1)%2^i) (((d-1)/2^u)%2^i)=true := by
  have legal := H.band.legal
  have digit := nerine_prefix legal (u+i)
  rw [pow_add,←Nat.div_div_eq_div_mul] at digit
  have dv := lav_digit (M:=2^i) (nerine_fifteen legal) (nerine_prefix legal i)
  have dy := lav_digit (M:=2^i) res digit
  have base : 3 < i ∨ (d-1)%2^i=0 := by
    by_cases hi : 3 < i
    · exact Or.inl hi
    have eight := H.eight
    have div : 2^3∣d-1 := by omega
    exact Or.inr (Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 2 (by omega : i≤3)).trans div))
  obtain ⟨y11,x11⟩ := nem_avoid (p:=11) bad H.main.big hp div (by decide) (by decide)
    (by decide) (by decide) i
  obtain ⟨y13,_⟩ := nem_avoid (p:=13) bad H.main.big hp div (by decide) (by decide)
    (by decide) (by decide) i
  have lg := H.large
  simp only [nemNode,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,
    bne_iff_ne,ne_eq]
  simp only [Nat.dvd_iff_mod_eq_zero] at y11 y13 x11
  exact ⟨⟨⟨⟨⟨⟨nem_mod H lo (by omega) (by omega),base⟩,dv⟩,dy⟩,y11⟩,y13⟩,x11⟩

theorem nem_reach (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (lo : (q-1)/2^u=N) (res : (d-1)/2^u%15=0) (div : 143∣(d-1)/2^u)
    (room : 82≤x+1) (hp : 4≤bayHeight d) (le : i+s≤82)
    (ok : nemSuffix N (d%11) s i ((d-1)%2^i) (((d-1)/2^u)%2^i)=true) : False := by
  induction s generalizing i with
  | zero =>
    rw [nemSuffix,nem_node bad H lo res div room hp (by omega)] at ok
    contradiction
  | succ s ih =>
    rw [nemSuffix,nem_node bad H lo res div room hp (by omega)] at ok
    simp only [Bool.not_true,Bool.false_or,List.all_eq_true] at ok
    obtain ⟨b,hb,eb⟩ := lav_child (d-1) i
    obtain ⟨c,hc,ec⟩ := lav_child ((d-1)/2^u) i
    apply ih (i:=i+1) (by omega)
    rw [eb,ec]
    exact ok b hb c hc

theorem nem_no (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 15≤t) (deep : t+10≤m) (bot : jsnBottom q m (t+10)=2^11*N)
    (ok : nemClear N=true) : False := by
  obtain ⟨lo,res,div⟩ := nem_zero bad H deep bot
  obtain ⟨room,hp⟩ := nem_room bad H tp deep
  rw [nemClear,List.all_eq_true] at ok
  have out := ok (d%11) (List.mem_range.mpr (by omega))
  apply nem_reach (i:=0) (s:=82) bad H lo res div room hp (by decide)
  simpa only [pow_zero,Nat.mod_one] using out

#print axioms nem_avoid
#print axioms nem_node
#print axioms nem_reach
#print axioms nem_no

end FiveSeedForest
