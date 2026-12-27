import JatrophaBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

def kglLow : List ℕ :=
  [9,17,137,145,209,241,273,365,429,493,1265,1453,1517,1777,1793,2029,2057,2185,
   2193,2257,2285,2289,2321,2413,2541,2817,3209,3281,3329,3345,3501,3585,3721,3841,3857,3977]

def kglHigh : List ℕ :=
  [0,1,2,4,8,16,17,32,33,34,64,65,66,68,128,129,130,132,136,256,257,258,260,264,
   272,273,512,513,514,516,520,528,529,544,545,546]

def kglWord (A : ℕ) : Bool :=
  (List.range 14).all fun i => lavDigit (2^i) (A%2^i)

theorem kgl_word (legal : Ivy z) : kglWord (z%8192)=true := by
  apply List.all_eq_true.mpr
  intro i hi
  have lo := List.mem_range.mp hi
  have dvd : 2^i∣8192 := pow_dvd_pow 2 (show i≤13 by omega)
  rw [Nat.mod_mod_of_dvd _ dvd]
  exact lav_digit (nerine_fifteen legal) (nerine_prefix legal i)

theorem kgl_table : ∀ a : Fin 1024, kglWord (8*a.val)=true →
    (kglLow.any fun z => decide (z<4096) && ((8*a.val+1)*(3+30*z)%8192 == 1))=true ∧
    (kglHigh.any fun z => decide (z<1024) && (120*z%8192 == 8*a.val))=true := by
  decide +kernel

theorem kgl_mask (legal : Ivy (d-1)) (eight : d%8=1) :
    (∃ z∈kglLow, z<4096 ∧ d*(3+30*z) ≡ 1 [MOD 8192]) ∧
    (∃ z∈kglHigh, z<1024 ∧ 120*z ≡ d-1 [MOD 8192]) := by
  let a : Fin 1024 := ⟨(d-1)%8192/8,by omega⟩
  have eq : 8*a.val=(d-1)%8192 := by dsimp [a];omega
  have tab := kgl_table a (by rw [eq];exact kgl_word legal)
  rw [eq] at tab
  obtain ⟨z,hz,h⟩ := List.any_eq_true.mp tab.1
  obtain ⟨y,hy,k⟩ := List.any_eq_true.mp tab.2
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h k
  refine ⟨⟨z,hz,h.1,?_⟩,⟨y,hy,k.1,k.2⟩⟩
  have pre := (Nat.mod_modEq (d-1) 8192).add_right 1
  rw [Nat.sub_add_cancel (show 1≤d by omega)] at pre
  exact (pre.symm.mul_right _).trans h.2

theorem kgl_power (fac : e=p^2) (large : 0<e) (step : t*p≤2^x)
    (budget : 2*x≤Nat.log 2 e+b) : t^2≤2^b := by
  by_contra! lt
  have := hlsPrior_nerine_power fac large step lt
  omega

theorem kgl_powers (lo : 23≤u) : 8192∣2^u ∧ 8192∣2^((u+3)/2) :=
  ⟨pow_dvd_pow 2 (show 13≤u by omega),pow_dvd_pow 2 (show 13≤(u+3)/2 by omega)⟩

#print axioms kgl_word
#print axioms kgl_table
#print axioms kgl_mask
#print axioms kgl_power
#print axioms kgl_powers

end FiveSeedForest
