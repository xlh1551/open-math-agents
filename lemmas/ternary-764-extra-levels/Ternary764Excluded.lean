import Ternary764Levels0
import Ternary764Levels5
import Ternary764Levels10
import Ternary764Levels15
import Ternary764Levels20
import Ternary764Levels25
import Ternary764Levels30
import Ternary764Levels35
import Ternary764Levels40
import Ternary764Levels45
import Ternary764Levels50
namespace Ternary764
def extraLevels : List ℕ := [28,31,43,61,62,64,65,66,73,77,81,86,88,90,93,99,103,107,116,132,133,144,147,150,164,166,172,184,207,228,232,251,268,275,284,286,287,298,299,316,334,338,343,353,376,416,417,425,431,452,459,480]
theorem forest_excluded {r : ℕ} {S : Finset ℕ} (F : Forest r S) : r∉extraLevels := by
  intro mem
  simp only [extraLevels,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq
  · exact level28 (eq ▸ F)
  · exact level31 (eq ▸ F)
  · exact level43 (eq ▸ F)
  · exact level61 (eq ▸ F)
  · exact level62 (eq ▸ F)
  · exact level64 (eq ▸ F)
  · exact level65 (eq ▸ F)
  · exact level66 (eq ▸ F)
  · exact level73 (eq ▸ F)
  · exact level77 (eq ▸ F)
  · exact level81 (eq ▸ F)
  · exact level86 (eq ▸ F)
  · exact level88 (eq ▸ F)
  · exact level90 (eq ▸ F)
  · exact level93 (eq ▸ F)
  · exact level99 (eq ▸ F)
  · exact level103 (eq ▸ F)
  · exact level107 (eq ▸ F)
  · exact level116 (eq ▸ F)
  · exact level132 (eq ▸ F)
  · exact level133 (eq ▸ F)
  · exact level144 (eq ▸ F)
  · exact level147 (eq ▸ F)
  · exact level150 (eq ▸ F)
  · exact level164 (eq ▸ F)
  · exact level166 (eq ▸ F)
  · exact level172 (eq ▸ F)
  · exact level184 (eq ▸ F)
  · exact level207 (eq ▸ F)
  · exact level228 (eq ▸ F)
  · exact level232 (eq ▸ F)
  · exact level251 (eq ▸ F)
  · exact level268 (eq ▸ F)
  · exact level275 (eq ▸ F)
  · exact level284 (eq ▸ F)
  · exact level286 (eq ▸ F)
  · exact level287 (eq ▸ F)
  · exact level298 (eq ▸ F)
  · exact level299 (eq ▸ F)
  · exact level316 (eq ▸ F)
  · exact level334 (eq ▸ F)
  · exact level338 (eq ▸ F)
  · exact level343 (eq ▸ F)
  · exact level353 (eq ▸ F)
  · exact level376 (eq ▸ F)
  · exact level416 (eq ▸ F)
  · exact level417 (eq ▸ F)
  · exact level425 (eq ▸ F)
  · exact level431 (eq ▸ F)
  · exact level452 (eq ▸ F)
  · exact level459 (eq ▸ F)
  · exact level480 (eq ▸ F)
theorem excluded_odd_multiples {t d k : ℕ} {S : Finset ℕ} (lev : t+3∈extraLevels)
    (odd : Odd d) (pr : ∀ q ∈ S, q.Prime ∧ 3<q) :
    ¬ ((2^(8*2^t*d)+1)*(3^764+1)*∏ q∈S,(q+1)) ∣ 2^k*3^764*∏ q∈S,q := by
  intro dv
  exact forest_excluded (completion_forest odd ⟨pr,dv⟩) lev

theorem excluded_target_cases {t : ℕ} (lev : t+3∈extraLevels) :
    ∃ P : ℕ, ∀ p : ℕ, p.Prime → p ≠ 2 → P < p →
      ∀ (S : Finset ℕ), (∀ q ∈ S, q.Prime ∧ 3 < q) → ∀ k : ℕ,
      ¬ ((2^(8*2^t*p)+1)*(3^764+1)*∏ q∈S,(q+1)) ∣ 2^k*3^764*∏ q∈S,q := by
  exact ⟨0,fun _ pp p2 _ _ pr _ => excluded_odd_multiples lev (pp.odd_of_ne_two p2) pr⟩
end Ternary764
