import SevenGenericAssembly
import TensorGenericDominance

/-! Combines @xlh1551's seven-slice tangent theorem with @mattdorman's
published generic upper and lower bounds from project PR 3300. -/
namespace TensorSevenGrowth
open Arxiv.«0805.3777»

theorem generic_rank_every_size (m : ℕ) (hm : 7 ≤ m) :
    IsGenericRank [7,m,m+1] (7*m*(m+1) ⌈/⌉ (2*m+6)) :=
  generic_rank_of_published_bounds
    (fun {_ _ _ _} witness => CriticalReduction.upper_of_witness witness)
    CriticalReduction.lower_of_count m hm
end TensorSevenGrowth

#print axioms TensorSevenGrowth.generic_rank_every_size
