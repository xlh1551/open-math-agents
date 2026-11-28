import FermatIndexClosure
import FermatClosurePrimeBlock72
namespace FermatIndexClosure
theorem exclude250 {S : Finset ℕ} (C : Rules 250 S) : False := by
  have hit : 2916513247664901672231194184906326679054237738765821706743837897199311952805889∣residue 2916513247664901672231194184906326679054237738765821706743837897199311952805889 250+1 := by decide +kernel
  have h0 := C.root 2916513247664901672231194184906326679054237738765821706743837897199311952805889 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  exact C.noSquare h0 (q:=3) (by norm_num) (by decide) (by decide) (by decide)
theorem exclude251 {S : Finset ℕ} (C : Rules 251 S) : False := by
  have hit : 2483788281013398950069551842716895472418469388169137840250018522273911908790580543489∣residue 2483788281013398950069551842716895472418469388169137840250018522273911908790580543489 251+1 := by decide +kernel
  have h0 := C.root 2483788281013398950069551842716895472418469388169137840250018522273911908790580543489 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  exact C.noSquare h0 (q:=3) (by norm_num) (by decide) (by decide) (by decide)
theorem exclude256 {S : Finset ℕ} (C : Rules 256 S) : False := by
  have hit : 17130909274892224204742287276924036176273326254751752815854448838235991288094780293121∣residue 17130909274892224204742287276924036176273326254751752815854448838235991288094780293121 256+1 := by decide +kernel
  have h0 := C.root 17130909274892224204742287276924036176273326254751752815854448838235991288094780293121 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=6287) prime6287 (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬6287∣residue 6287 256+1) (C.exceptional h1 (by decide))
theorem exclude259 {S : Finset ℕ} (C : Rules 259 S) : False := by
  have hit : 271633531123727085814230920372446328111957704606740840259311919391091836851300398530561∣residue 271633531123727085814230920372446328111957704606740840259311919391091836851300398530561 259+1 := by decide +kernel
  have h0 := C.root 271633531123727085814230920372446328111957704606740840259311919391091836851300398530561 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  exact C.noSquare h0 (q:=3) (by norm_num) (by decide) (by decide) (by decide)
theorem exclude274 {S : Finset ℕ} (C : Rules 274 S) : False := by
  have hit : 14115943365514250354145507721473048310634465196002943340227966648657758190783005999517879087661057∣residue 14115943365514250354145507721473048310634465196002943340227966648657758190783005999517879087661057 274+1 := by decide +kernel
  have h0 := C.root 14115943365514250354145507721473048310634465196002943340227966648657758190783005999517879087661057 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=359) (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬359∣residue 359 274+1) (C.exceptional h1 (by decide))
theorem exclude284 {S : Finset ℕ} (C : Rules 284 S) : False := by
  have hit : 131957449045304910698095744085372069143037300769353295703839631164445734977400288187812709138433∣residue 131957449045304910698095744085372069143037300769353295703839631164445734977400288187812709138433 284+1 := by decide +kernel
  have h0 := C.root 131957449045304910698095744085372069143037300769353295703839631164445734977400288187812709138433 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=11) (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬11∣residue 11 284+1) (C.exceptional h1 (by decide))
#print axioms exclude250
#print axioms exclude251
#print axioms exclude256
#print axioms exclude259
#print axioms exclude274
#print axioms exclude284
end FermatIndexClosure
