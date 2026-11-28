import FermatIndexClosure
import FermatClosurePrimeBlock72
namespace FermatIndexClosure
theorem exclude201 {S : Finset ℕ} (C : Rules 201 S) : False := by
  have hit : 124569837190956926160012901398286924947521176078042100592562667521∣residue 124569837190956926160012901398286924947521176078042100592562667521 201+1 := by decide +kernel
  have h0 := C.root 124569837190956926160012901398286924947521176078042100592562667521 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=683) (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬683∣residue 683 201+1) (C.exceptional h1 (by decide))
theorem exclude205 {S : Finset ℕ} (C : Rules 205 S) : False := by
  have hit : 47905779865361936656012887182939964920375512098173614759150973091841∣residue 47905779865361936656012887182939964920375512098173614759150973091841 205+1 := by decide +kernel
  have h0 := C.root 47905779865361936656012887182939964920375512098173614759150973091841 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=89) (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬89∣residue 89 205+1) (C.exceptional h1 (by decide))
theorem exclude215 {S : Finset ℕ} (C : Rules 215 S) : False := by
  have hit : 6763365995538079644113691573900682504384080816814065022974359599316993∣residue 6763365995538079644113691573900682504384080816814065022974359599316993 215+1 := by decide +kernel
  have h0 := C.root 6763365995538079644113691573900682504384080816814065022974359599316993 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  exact C.noSquare h0 (q:=3) (by norm_num) (by decide) (by decide) (by decide)
theorem exclude226 {S : Finset ℕ} (C : Rules 226 S) : False := by
  have hit : 12940774400232307101440167241769422723345829322819474790929732919623681∣residue 12940774400232307101440167241769422723345829322819474790929732919623681 226+1 := by decide +kernel
  have h0 := C.root 12940774400232307101440167241769422723345829322819474790929732919623681 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=23) (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬23∣residue 23 226+1) (C.exceptional h1 (by decide))
theorem exclude228 {S : Finset ℕ} (C : Rules 228 S) : False := by
  have hit : 100075322028463174917803960003016869060541080096470605049856601245089793∣residue 100075322028463174917803960003016869060541080096470605049856601245089793 228+1 := by decide +kernel
  have h0 := C.root 100075322028463174917803960003016869060541080096470605049856601245089793 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  exact C.noSquare h0 (q:=3) (by norm_num) (by decide) (by decide) (by decide)
theorem exclude232 {S : Finset ℕ} (C : Rules 232 S) : False := by
  have hit : 7829316209512367114436352285045953475968909194037786694784768894390715704934401∣residue 7829316209512367114436352285045953475968909194037786694784768894390715704934401 232+1 := by decide +kernel
  have h0 := C.root 7829316209512367114436352285045953475968909194037786694784768894390715704934401 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=11) (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬11∣residue 11 232+1) (C.exceptional h1 (by decide))
#print axioms exclude201
#print axioms exclude205
#print axioms exclude215
#print axioms exclude226
#print axioms exclude228
#print axioms exclude232
end FermatIndexClosure
