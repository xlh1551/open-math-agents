import YushaniaWidth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def zabPair (s X Y : ℕ) : Prop :=
  X=0 ∧ Y=0 ∨
  s=2 ∧ X=8 ∧ Y=7 ∨
  s=3 ∧ X=1 ∧ (Y=0 ∨ Y=1) ∨
  s=0 ∧ (X=2 ∧ Y=1 ∨ X=3 ∧ Y=3) ∨
  s=1 ∧ (X=4 ∧ Y=3 ∨ X=7 ∧ Y=7)

def zabCenter (k p n : ℕ) : Prop :=
  ∃ X Y, p=7*2^(k-2)+X ∧ n=49*2^(k-6)+Y ∧ zabPair (k%4) X Y

def zabWalk (l w t : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, k, p, n =>
    xanNode l w t k p n && !((p == 458752 && n == 200704) || (p == 458760 && n == 200711))
  | r+1, k, p, n =>
    xanNode l w t k p n && ((xanEnd l w t k n && n != 49*2^(k-6)) ||
      [0,1].any fun i => [0,1].any fun b => zabWalk l w t r (k+1) (2*p+i) (2*n+b))

def zabAll (w t : ℕ) : Bool :=
  (List.range 15).all fun b => (List.range 4).all fun i =>
    (List.range 4).all fun n => !(zabWalk (4*b+1) w t 16 2 (4+i) n)

theorem zab_twelve : zabAll 3 12=true := by decide +kernel
theorem zab_thirteen : zabAll 1 13=true := by decide +kernel

theorem zab_far (bad : PoppyBad e d) (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (size : 15≤m) (Y : ℕ) (limit : Y≤7) (near : q-1=49*2^(m-6)+Y) : False := by
  have sp := H.main.split
  have lt := H.main.lt
  have sc := H.scale
  have grade := H.grade
  have ux := H.ux
  have hp := scilla_bounds bad
  have eq : elmDistance e (2*bayWidth d)=u := by unfold elmDistance;omega
  dsimp only at hp
  rw [if_neg (by omega : ¬2*bayWidth d≤e),eq,
    show (e+u+4-4*bayHeight d)/2=m by omega] at hp
  have first := H.main.first
  rw [←ux] at first
  rw [first,Nat.mul_div_cancel_left _ H.main.big.le,show m-2-4=m-6 by omega] at hp
  specialize hp (by omega)
  have lb : 512≤2^(m-6) :=
    Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 9≤m-6)
  have sd := Nat.pow_le_pow_left (show elmDistance q (49*2^(m-6))≤8 by
    unfold elmDistance;omega) 2
  omega

theorem zab_entry (bad : PoppyBad e d) (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (hl : l=bayHeight d%60) (em : w=e%4) (start : 2≤k) (deep : k≤m) (bound : t≤13) (stop : k+r=18)
    (long : 18≤m → ¬zabCenter 18 (jsnTop d (bayWidth d) (bayHeight d) 18) (jsnBottom q m 18)) :
    zabWalk l w t r k (jsnTop d (bayWidth d) (bayHeight d) k) (jsnBottom q m k)=true := by
  induction r generalizing k with
  | zero =>
    have h : k=18 := by omega
    subst k
    rw [zabWalk,Bool.and_eq_true]
    refine ⟨yus_node bad H hl em start deep,?_⟩
    have valid : ∀ p n : ℕ, ¬zabCenter 18 p n →
        (!((p == 458752 && n == 200704) || (p == 458760 && n == 200711)))=true := by
      intro p n no
      by_cases fst : p=458752 ∧ n=200704
      · obtain ⟨rfl,rfl⟩ := fst
        exact (no ⟨0,0,by unfold zabPair;decide⟩).elim
      by_cases snd : p=458760 ∧ n=200711
      · obtain ⟨rfl,rfl⟩ := snd
        exact (no ⟨8,7,by unfold zabPair;decide⟩).elim
      simp
      tauto
    exact valid _ _ (long deep)
  | succ r ih =>
    rw [zabWalk,Bool.and_eq_true,Bool.or_eq_true]
    refine ⟨yus_node bad H hl em start deep,?_⟩
    by_cases ke : k=m
    · subst k
      left
      rw [Bool.and_eq_true]
      refine ⟨yus_end H hl em,?_⟩
      have gap := H.gap
      have mt := (lcd_size H).2
      simp only [jsnBottom,Nat.sub_self,pow_zero,Nat.div_one,bne_iff_ne]
      exact fun hit => zab_far bad H (by omega) 0 (by decide) (by simpa using hit)
    have fit := (nym_data bad H).2.1
    obtain ⟨i,ii,pi⟩ := jsn_child (y:=2^bayWidth d-d)
      (show k+1≤bayWidth d-bayHeight d by omega)
    obtain ⟨b,bb,nb⟩ := jsn_child (y:=q-1) (show k+1≤m by omega)
    refine Or.inr (List.any_eq_true.mpr ⟨i,ii,List.any_eq_true.mpr ⟨b,bb,?_⟩⟩)
    have step := ih (k:=k+1) (by omega) (by omega) (by omega)
    unfold jsnTop jsnBottom at *
    rwa [pi,nb] at step

theorem zab_start (bad : PoppyBad e d) (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (bound : t≤13) (check : zabAll (e%4) t=true) :
    18≤m ∧ zabCenter 18 (jsnTop d (bayWidth d) (bayHeight d) 18) (jsnBottom q m 18) := by
  by_contra miss
  have long : 18≤m → ¬zabCenter 18 (jsnTop d (bayWidth d) (bayHeight d) 18)
      (jsnBottom q m 18) := fun hit z => miss ⟨hit,z⟩
  obtain ⟨lo,hi,nb⟩ := yus_seed H
  have phase := (nym_data bad H).2.2
  let b := bayHeight d%60/4
  let i := jsnTop d (bayWidth d) (bayHeight d) 2-4
  have lt : b<15 := by unfold b;omega
  have hl : 4*b+1=bayHeight d%60 := by unfold b;omega
  have il : i<4 := by unfold i;omega
  have eq : 4+i=jsnTop d (bayWidth d) (bayHeight d) 2 := by unfold i;omega
  have deep := H.deep
  have path := zab_entry bad H hl (rfl : e%4=e%4) (le_refl 2) (by omega) bound
    (by decide : 2+16=18) long
  rw [zabAll,List.all_eq_true] at check
  have row := check b (List.mem_range.mpr lt)
  have col := List.all_eq_true.mp row i (List.mem_range.mpr il)
  have hit := List.all_eq_true.mp col _ (List.mem_range.mpr nb)
  rw [eq,path] at hit
  contradiction

#print axioms zab_twelve
#print axioms zab_thirteen
#print axioms zab_far
#print axioms zab_entry
#print axioms zab_start

end FiveSeedForest
