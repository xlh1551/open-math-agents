import FivePeriodRow
namespace FiveLeafProduct
def periodBlock24 : List (ℕ×ℕ) := [(19309,77237), (19319,386381), (19387,77549), (19471,545189), (19477,779081), (19483,77933), (19541,390821), (19543,78173), (19597,313553), (19609,78437), (19699,78797), (19751,158009), (19801,792041), (19843,317489), (19913,398261), (19993,79973)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem periodBlock24_correct : periodBlock24.all periodValid=true := by decide +kernel
end FiveLeafProduct
