import FiveSparseKeyTree
namespace FiveBothPool
open FiveSparseKeys
/-- Store each group of sorted keys as 30-bit digits. The soundness of
membership and bounded traversal is inherited from the same binary tree. -/
def unpack : ℕ → ℕ → ℕ → Keys
  | 0,_,_ => .nil
  | fuel+1, size, data =>
      if size=0 then .nil else
        let half := size/2
        .node (unpack fuel half data) ((data >>> (30*half)) % 1073741824)
          (unpack fuel (size-1-half) (data >>> (30*(half+1))))
end FiveBothPool
