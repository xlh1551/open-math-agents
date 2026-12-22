import JasminePhase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

def jasmineFirst (e : ℕ) : ℕ :=
  let r := e%16
  if r=1 then 33
  else if r=3 ∧ e%240≠163 ∧ e%240≠211 then 19
  else if r%3=2 then r+16 else r

def jasmineNext (G : ℕ) : ℕ :=
  if G%3=1 then G+32 else G+16

theorem jasmine_first (res : e%6=1) (low : 3≤g) (par : g%16=e%16)
    (three : g%3≠2) (edge : g=3 → e%240=163 ∨ e%240=211) :
    jasmineFirst e≤g ∧ jasmineFirst e%16=g%16 ∧ jasmineFirst e%3≠2 := by
  unfold jasmineFirst
  dsimp only
  have odd : e%16%2=1 := by omega
  have bound := Nat.mod_lt e (by decide : 0<16)
  generalize e%16=r at par odd bound ⊢
  have few : g=r ∨ g=r+16 ∨ r+32≤g := by
    have := Nat.mod_add_div g 16
    rcases (show g/16=0 ∨ g/16=1 ∨ 2≤g/16 by omega) with z|z|z <;> omega
  interval_cases r
  all_goals try omega
  all_goals norm_num
  all_goals try omega
  all_goals split_ifs <;> try omega
  all_goals simp
  all_goals omega

theorem jasmine_next (lt : G<g) (same : G%16=g%16) (three : g%3≠2) (ok : G%3≠2) :
    jasmineNext G≤g ∧ jasmineNext G%16=g%16 ∧ jasmineNext G%3≠2 := by
  unfold jasmineNext
  split <;> omega

def JasminePossible (e G : ℕ) : Prop :=
  let h := (e+4-G)/4
  h.Prime ∧ (2^h-1).Prime ∧ (G=3 → (2*2^h-3).Prime ∧ (4*2^h-7).Prime)

theorem jasmine_failure {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n)) :
    let e := padicValNat 2 n
    let h := bayHeight d
    let g := e+4-4*h
    g%16=e%16 ∧ g%3≠2 ∧ g+12≤Nat.log 2 e ∧
      jasmineFirst e≤g ∧ jasmineFirst e%16=g%16 ∧ jasmineFirst e%3≠2 ∧
      JasminePossible e g ∧ (g=7 → h%12=1) := by
  intro e h g
  have res : e%6=1 := D.residue
  have phase : h%4=1 := jasmine_height D free bad
  obtain ⟨_,_,_,_,low,cap,three,_⟩ := (gardenia_data D free).resolve_left (Nat.not_le.mpr bad)
  change 3≤g at low
  change g≤Nat.log 2 e-12 at cap
  change g%3≠2 at three
  have form : g+4*h=e+4 := by unfold g at low ⊢;omega
  have par : g%16=e%16 := by omega
  have edge (v : g=3) : e%240=163 ∨ e%240=211 := by
    have hit := ((iris_candidate D free).resolve_left (Nat.not_le.mpr bad)).2.2.2.2.2.2
    exact (hit (show e+1=4*h by omega)).2.2.2
  obtain ⟨l,p,t⟩ := jasmine_first res low par three edge
  refine ⟨par,three,by omega,l,p,t,?_,by omega⟩
  unfold JasminePossible
  rw [show (e+4-g)/4=h by omega]
  obtain ⟨m0,hp,_⟩ := camellia_leaf D free
  refine ⟨hp,m0,?_⟩
  intro v
  obtain ⟨_,_,m1,m2,_⟩ := gardenia_equality D free bad (show e+1=4*h by omega)
  exact ⟨m1,m2⟩

#print axioms jasmine_first
#print axioms jasmine_next
#print axioms jasmine_failure

end FiveSeedForest
