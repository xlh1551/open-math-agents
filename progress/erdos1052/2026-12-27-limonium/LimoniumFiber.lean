import KigeliaExamples

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

noncomputable def lmnFiber (R u L X B Y : ℕ) : Finset ℕ :=
  (range (2^R)).filter fun r => Odd r ∧
    ∃ c : ℕ, 0<c ∧ c<2^L ∧ X+B*(r*c) ≡ Y [MOD 2^u]

theorem lmn_odd_card (S : Finset ℕ) (ur : u≤R)
    (hit : ∀ r∈S, r<2^R ∧ ∃ a : ℕ, a<2^k ∧ (2*a+1)*r ≡ T [MOD 2^u]) :
    S.card≤2^(R-u+k) := by
  have aux : ∀ r, ∃ a : ℕ, r∈S → a<2^k ∧ (2*a+1)*r ≡ T [MOD 2^u] := by
    intro r
    by_cases hr : r∈S
    · obtain ⟨a,h⟩ := (hit r hr).2
      exact ⟨a,fun _ => h⟩
    exact ⟨0,fun h => (hr h).elim⟩
  choose f hf using aux
  have bound : S.card≤((range (2^(R-u))) ×ˢ (range (2^k))).card := by
    apply card_le_card_of_injOn (fun r : ℕ => (r/2^u,f r))
    · intro r hr
      refine mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr (hf r hr).1⟩
      apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      rw [←pow_add,Nat.sub_add_cancel ur]
      exact (hit r hr).1
    intro r hr s hs eq
    simp only [Prod.mk.injEq] at eq
    have md := (hf r hr).2
    rw [eq.2] at md
    have odd : Odd (2*f s+1) := Nat.odd_iff.mpr (by omega)
    have rem : r%2^u=s%2^u := Nat.ModEq.cancel_left_of_coprime
      ((Nat.coprime_two_right.mpr odd).pow_right u).symm (md.trans (hf s hs).2.symm)
    calc
      r = r%2^u+2^u*(r/2^u) := (Nat.mod_add_div _ _).symm
      _ = s := by rw [rem,eq.1,Nat.mod_add_div]
  rwa [card_product,card_range,card_range,←pow_add] at bound

theorem lmn_parity (odd : Odd r) (md : r*c ≡ T [MOD 2^(v+1)]) : c%2=T%2 := by
  have eq : (r*c)%2=T%2 := md.of_dvd (pow_dvd_pow 2 (show 1≤v+1 by omega))
  rwa [Nat.mul_mod,Nat.odd_iff.mp odd,one_mul,Nat.mod_mod] at eq

theorem lmn_raw_card (S : Finset ℕ) (lu : L≤u) (ur : u≤R)
    (hit : ∀ r∈S, r<2^R ∧ Odd r ∧ ∃ c : ℕ, 0<c ∧ c<2^L ∧ r*c ≡ T [MOD 2^u]) :
    S.card≤2^(R-u+L-1) := by
  induction L generalizing u T with
  | zero =>
    have none : S=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨_,_,c,pos,lt,_⟩ := hit r hr
      rw [pow_zero] at lt
      omega
    rw [none,card_empty]
    exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨v,rfl⟩ : ∃ v, u=v+1 := ⟨u-1,by omega⟩
    by_cases ev : T%2=0
    · rw [show R-(v+1)+(k+1)-1=R-v+k-1 by omega]
      apply ih (u:=v) (T:=T/2) (by omega) (by omega)
      intro r hr
      obtain ⟨lt,odd,c,pos,cap,md⟩ := hit r hr
      have par := lmn_parity odd md
      rw [pow_succ] at cap
      refine ⟨lt,odd,c/2,by omega,by omega,?_⟩
      have eq : 2*(r*(c/2)) ≡ 2*(T/2) [MOD 2*2^v] := by
        rw [mul_left_comm 2 r,show 2*(c/2)=c by omega,show 2*(T/2)=T by omega,
          mul_comm 2 (2^v),←pow_succ]
        exact md
      exact Nat.ModEq.mul_left_cancel' (by decide : (2:ℕ)≠0) eq
    rw [show R-(v+1)+(k+1)-1=R-(v+1)+k by omega]
    apply lmn_odd_card (T:=T) S ur
    intro r hr
    obtain ⟨lt,odd,c,_,cap,md⟩ := hit r hr
    have par := lmn_parity odd md
    rw [pow_succ] at cap
    refine ⟨lt,c/2,by omega,?_⟩
    rw [show 2*(c/2)+1=c by omega,mul_comm c]
    exact md

theorem lmn_fiber_card (lu : L≤u) (ur : u≤R) (oddB : Odd B) (X Y : ℕ) :
    (lmnFiber R u L X B Y).card≤2^(R-u+L-1) := by
  rcases (lmnFiber R u L X B Y).eq_empty_or_nonempty with none|⟨s,hs⟩
  · rw [none,card_empty]
    exact Nat.zero_le _
  obtain ⟨_,_,a,_,_,base⟩ := mem_filter.mp hs
  apply lmn_raw_card (T:=s*a) _ lu ur
  intro r hr
  obtain ⟨small,odd,c,pos,lt,md⟩ := mem_filter.mp hr
  exact ⟨mem_range.mp small,odd,c,pos,lt,Nat.ModEq.cancel_left_of_coprime
    ((Nat.coprime_two_right.mpr oddB).pow_right u).symm
      (Nat.ModEq.add_left_cancel' X (md.trans base.symm))⟩

#print axioms lmn_odd_card
#print axioms lmn_parity
#print axioms lmn_raw_card
#print axioms lmn_fiber_card

end FiveSeedForest
