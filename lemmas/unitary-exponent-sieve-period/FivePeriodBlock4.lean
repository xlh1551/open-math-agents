import FivePeriodRow
namespace FiveLeafProduct
def periodBlock4 : List (ℕ×ℕ) := [(1571,691241), (1579,6317), (1597,6389), (1601,12809), (1607,668513), (1619,12953), (1627,45557), (1657,26513), (1663,6653), (1697,13577), (1699,67961), (1721,96377), (1747,27953), (1753,7013), (1777,7109), (1811,14489), (1823,58337), (1831,95213), (1847,125597), (1879,7517), (1951,54629), (1987,7949), (2017,8069), (2027,16217), (2029,8117), (2069,41381), (2081,41621), (2089,83561), (2099,92357), (2111,16889), (2143,8573), (2207,17657)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem periodBlock4_correct : periodBlock4.all periodValid=true := by decide +kernel
end FiveLeafProduct
