import ZelkovaPrime

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

abbrev ZelkCode := ℕ × ℕ × ℕ × ℕ × ℕ

noncomputable def zelkCodes (A w : ℕ) : Finset ZelkCode :=
  range (w+1) ×ˢ range 2 ×ˢ range 2 ×ˢ range (A+1) ×ˢ quillAll (w+A+4)

noncomputable def zelkGroup (E D A w : ℕ) (c : ZelkCode) : Finset ℕ :=
  (range (2^w)).filter fun i => ∃ x,
    ZelkPoint E D A w (Nat.log 2 (E+D*2^c.1)+c.2.1) c.2.2.2.1 c.2.2.1 c.2.2.2.2 i x

noncomputable def zelkSlice (E D A N : ℕ) : Finset ℕ :=
  (range N).filter fun i => ZelkBad (E+D*i) A

attribute [local irreducible] quillAll

theorem zelk_assign (step : YlangStep D a) (bad : ZelkBad (E+D*i) A)
    (pos : 0 < i) (size : i < 2^w) : ∃ c ∈ zelkCodes A w, i ∈ zelkGroup E D A w c := by
  obtain ⟨d,s,r,q,k,z,H⟩ := zelk_prime bad
  let j := Nat.log 2 i
  have lo : 2^j ≤ i := Nat.pow_log_le_self 2 pos.ne'
  have hi : i < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) i
  have jw : j ≤ w := (Nat.log_lt_of_lt_pow pos.ne' size).le
  obtain ⟨_,lb,ub⟩ := ylang_scale step E lo hi
  rw [←H.scale] at lb ub
  let y := s-Nat.log 2 (E+D*2^j)
  have bit : y < 2 := by unfold y; omega
  have flag : Nat.log 2 (E+D*2^j)+y=s := Nat.add_sub_of_le lb
  refine ⟨(j,y,z,r,(d-1)%2^(w+A+4)),mem_product.mpr ⟨mem_range.mpr (by omega),
    mem_product.mpr ⟨mem_range.mpr bit,mem_product.mpr ⟨mem_range.mpr H.sign,
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le H.short),quill_all_mem H.path _⟩⟩⟩⟩,
    mem_filter.mpr ⟨mem_range.mpr size,k,size,d,q,?_,rfl⟩⟩
  dsimp only
  rwa [flag]

theorem zelk_group (step : YlangStep D a) (room : a ≤ A) (E w : ℕ) (c : ZelkCode) :
    ∃ M : ℕ, 0 < M ∧ M < 2^(w+2*A+2) ∧ (zelkGroup E D A w c).card ≤ M.divisors.card := by
  apply zelk_fiber (s:=Nat.log 2 (E+D*2^c.1)+c.2.1) (r:=c.2.2.2.1)
    (b:=c.2.2.1) (u:=c.2.2.2.2) step room
  intro i hi
  exact (mem_filter.mp hi).2

#print axioms zelk_assign
#print axioms zelk_group

end FiveSeedForest
