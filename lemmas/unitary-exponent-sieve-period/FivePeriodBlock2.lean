import FivePeriodRow
namespace FiveLeafProduct
def periodBlock2 : List (ℕ×ℕ) := [(631,328121), (659,5273), (673,2693), (677,5417), (691,11057), (709,2837), (727,2909), (733,627449), (739,2957), (773,961613), (809,6473), (827,36389), (853,3413), (881,292493), (883,3533), (911,29153), (919,3677), (929,7433), (937,802073), (947,189401), (967,328781), (971,19421), (991,27749), (997,3989), (1031,32993), (1033,4133), (1039,4157), (1051,92489), (1063,4253), (1087,4349), (1093,4373), (1097,114089)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem periodBlock2_correct : periodBlock2.all periodValid=true := by decide +kernel
end FiveLeafProduct
