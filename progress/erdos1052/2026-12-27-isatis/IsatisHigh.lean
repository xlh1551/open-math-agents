import IsatisData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ist_prime (bad : PoppyBad e d) (H : IstData e d (bayWidth d) (bayHeight d) u m q)
    (hl : l=bayHeight d%60) (km : k≤m) :
    nymHigh l k (jsnTop d (bayWidth d) (bayHeight d) k)=true := by
  have height := H.height
  have width := H.fit
  have hj := H.lower.ha
  have eq := H.band.sum
  generalize hx : 2^bayWidth d-d=D at eq
  rw [show bayWidth d=bayHeight d+k+(bayWidth d-bayHeight d-k) by omega,pow_add] at eq
  have fl := endive_floor H.band.pos eq (by positivity)
  unfold jsnTop
  rw [hx,nymHigh,List.all_eq_true]
  intro r rr
  have test : r.Prime ∧ r≠2 ∧ r≤41 ∧ 2^60 ≡ 1 [MOD r] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rr
    rcases rr with rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨pr,odd,small,cycle⟩ := test
  simp only [Bool.not_eq_true',beq_eq_false_iff_ne]
  intro hit
  have aux : D/2^(bayWidth d-bayHeight d-k) ≡ 2^(bayHeight d+k) [MOD r] := by
    have md := (nym_reduce cycle hl).mul_right (2^k)
    rw [←pow_add,←pow_add] at md
    exact (show _ ≡ 2^(l+k) [MOD r] from hit).trans md.symm
  rw [←fl,show ∀ x y : ℕ, x+(y+1)=(x+1)+y by intros;omega] at aux
  exact saffron_avoid bad pr odd (by omega) _ (Nat.add_modEq_right_iff.mp aux.symm)

theorem ist_high (bad : PoppyBad e d)
    (H : IstData e d (bayWidth d) (bayHeight d) u m q) (hl : l=bayHeight d%60)
    (deep : k≤m) :
    oleHigh l k (jsnTop d (bayWidth d) (bayHeight d) k)=true := by
  have ha := H.lower.ha
  have phase := H.phase
  rw [oleHigh,Bool.and_eq_true]
  exact ⟨jsn_high H.band (h:=bayHeight d) (by omega) (by omega) (deep.trans H.fit) rfl,
    ist_prime bad H hl deep⟩

theorem ist_top (bad : PoppyBad e d)
    (H : IstData e d (bayWidth d) (bayHeight d) u m q)
    (deep : k+1≤m) :
    ∃ i ∈ hlsTop k (jsnTop d (bayWidth d) (bayHeight d) k),
      jsnTop d (bayWidth d) (bayHeight d) (k+1)=2*jsnTop d (bayWidth d) (bayHeight d) k+i := by
  obtain ⟨i,hi,eq⟩ := jsn_child (y:=2^bayWidth d-d) (deep.trans H.fit)
  change jsnTop d (bayWidth d) (bayHeight d) (k+1)=
    2*jsnTop d (bayWidth d) (bayHeight d) k+i at eq
  refine ⟨i,?_,eq⟩
  unfold hlsTop
  split
  · exact hi
  next nz =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi ⊢
    rcases hi with h|h
    · exact h
    have old := ist_high bad H rfl (by omega : k≤m)
    have hit := ist_high bad H rfl deep
    rw [oleHigh,Bool.and_eq_true] at old hit
    have nx := hit.1
    rw [eq,h,pow_succ' 2 (k+1),show 2*jsnTop d (bayWidth d) (bayHeight d) k+1+1=
      2*(jsnTop d (bayWidth d) (bayHeight d) k+1) by omega] at nx
    exact False.elim (nz (hls_even old.1 nx))

theorem ist_seed (H : IstData e d j h u m q) :
    4≤jsnTop d j h 2 ∧ jsnTop d j h 2<8 := by
  have sz := H.fit
  have lo := H.band.low
  have hi := H.band.high
  have deep := H.deep
  have hp : 0<2^(j-h-2) := by positivity
  have eq : 2^(j-h)=4*2^(j-h-2) := by
    rw [show 4=(2:ℕ)^2 by decide,←pow_add,show 2+(j-h-2)=j-h by omega]
  rw [eq] at lo hi
  unfold jsnTop
  exact ⟨(Nat.le_div_iff_mul_le hp).mpr lo,(Nat.div_lt_iff_lt_mul hp).mpr (by omega)⟩

#print axioms ist_prime
#print axioms ist_high
#print axioms ist_top
#print axioms ist_seed

end FiveSeedForest
