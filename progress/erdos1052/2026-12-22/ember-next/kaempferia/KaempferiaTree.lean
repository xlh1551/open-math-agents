import JasionePrefix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def kmpAlive (w t : ℕ) (finish : Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, k, p, n => jsnTest w t k p n && (!finish || n%2 == 0)
  | r+1, k, p, n =>
    jsnTest w t k p n && [0,1].any fun i =>
      [0,1].any fun b => kmpAlive w t finish r (k+1) (2*p+i) (2*n+b)

theorem kmp_path (H : EndiveRecord e d j h u g m t f x q) (em : w=e%4)
    (small : t≤9) (finish : Bool) (start : 8≤k) (deep : k+r≤m) (size : k+r≤j-h)
    (endat : finish=true → k+r=m) :
    kmpAlive w t finish r k (jsnTop d j h k) (jsnBottom q m k)=true := by
  induction r generalizing k with
  | zero =>
    rw [kmpAlive,Bool.and_eq_true]
    refine ⟨jsn_test H em small start (by omega) (by omega),?_⟩
    cases finish with
    | false => rfl
    | true =>
      have ke : k=m := by simpa using endat rfl
      have oq := H.main.oq
      simp only [jsnBottom,ke,Nat.sub_self,pow_zero,Nat.div_one,Bool.not_true,Bool.false_or,
        beq_iff_eq]
      omega
  | succ r ih =>
    rw [kmpAlive,Bool.and_eq_true,List.any_eq_true]
    obtain ⟨i,ii,pi⟩ := jsn_child (y:=2^j-d) (show k+1≤j-h by omega)
    obtain ⟨b,bb,nb⟩ := jsn_child (y:=q-1) (show k+1≤m by omega)
    refine ⟨jsn_test H em small start (by omega) (by omega),i,ii,List.any_eq_true.mpr ⟨b,bb,?_⟩⟩
    have step := ih (k:=k+1) (by omega) (by omega) (by omega) (fun he => by
      have := endat he
      omega)
    unfold jsnTop jsnBottom at *
    rwa [pi,nb] at step

def kmpEmpty (w t r : ℕ) (finish : Bool) (roots : List ℕ) : Bool :=
  roots.all fun n => (List.range 256).all fun a =>
    !(kmpAlive w t finish r 8 (256+a) n)

theorem kmp_nine : kmpEmpty 1 9 9 false [64,241,248]=true := by decide +kernel

theorem kmp_three : kmpEmpty 3 3 19 false [71]=true := by decide +kernel

theorem kmp_short : kmpEmpty 3 3 17 true [71]=true := by decide +kernel

theorem kmp_apply {roots : List ℕ} {finish : Bool}
    (H : EndiveRecord e d j h u g m t f x q) (em : w=e%4)
    (small : t≤9) (deep : 8+r≤m) (size : 8+r≤j-h)
    (endat : finish=true → 8+r=m)
    (check : kmpEmpty w t r finish roots=true) :
    jsnBottom q m 8 ∉ roots := by
  intro mem
  have path := kmp_path H em small finish (k:=8) le_rfl deep size endat
  let p := jsnTop d j h 8
  have hc := H.main.hc
  obtain ⟨low,up,_⟩ := endive_high H.band (by omega : j=j-h+h) H.odd
    (by omega) (rfl : p=(2^j-d)/2^(j-h-8))
  rw [kmpEmpty,List.all_eq_true] at check
  have row := check _ mem
  rw [List.all_eq_true] at row
  have hit := row (p-256) (List.mem_range.mpr (by omega))
  rw [show 256+(p-256)=p by omega] at hit
  change kmpAlive w t finish r 8 p (jsnBottom q m 8)=true at path
  rw [path] at hit
  contradiction

#print axioms kmp_path
#print axioms kmp_nine
#print axioms kmp_three
#print axioms kmp_short
#print axioms kmp_apply

end FiveSeedForest
