import Robinia53Complete

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t03518 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t03517 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t03519 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03517 psf13_t03518

def psf13_k03520 : PnxKey :=
  (5,57038,17,529147865164459737324289617278087908347449915965274866057216,529138410926784862953385725200604582303445714017074108566019,[57037, 12553, 9241, 9157, 8053, 5323, 4597, 3001, 2887, 1933, 1801, 1291, 1153, 631, 373])

theorem psf13_t03520 : pnxDone false psf13_k03520 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k03521 : PnxKey :=
  (4,698654,16,810453610831755353056564647755429231460632732606979519807488,810452502811910992624805984168014613401480144253999584006181,[698653, 23977, 14173, 9241, 9157, 8053, 6277, 5323, 4597, 3001, 1933, 1801, 1291, 1153])

theorem psf13_t03521 : pnxDone false psf13_k03521 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k03522 : PnxKey :=
  (4,673574,16,1252519149987861934478875019801567065499395473594822107856896,1252517504345680624965609248259658947984105677483453902555007,[673573, 23977, 14173, 9241, 9157, 8053, 6277, 5323, 4597, 3001, 2887, 1933, 1291, 1153])

theorem psf13_t03522 : pnxDone false psf13_k03522 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k03523 : PnxKey :=
  (5,23978,17,6697973312849948985474340303612592205935841394902333128704,6697954568693479277890958546843095978524629291355368462861,[23977, 14173, 9241, 9157, 8053, 6277, 5323, 4597, 3001, 2887, 1933, 1801, 1291, 1153])

theorem psf13_t03523 : pnxDone false psf13_k03523 = true :=
  by
    apply pyt_done (pnx_cons psf13_t03521 (pnx_cons psf13_t03522 (pnx_nil false)))
    decide +kernel

def psf13_k03524 : PnxKey :=
  (5,58949642,15,4659642684452590645169210840484688865882674143418021640667136,4659642682371881106173997840478454202611229708754234324463641,[58949641, 18481, 16411, 9157, 8053, 6277, 5323, 4597, 3001, 2887, 1933, 1801, 1153, 631])

theorem psf13_t03524 : pnxDone false psf13_k03524 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k03525 : PnxKey :=
  (5,58422914,15,4618007752835342218408669786679343058993898532618045985128448,4618007751479503910884282297600016786057741431386363280611397,[58422913, 18481, 16411, 9157, 8053, 6277, 5323, 4597, 3001, 2887, 1933, 1801, 1153, 631])

theorem psf13_t03525 : pnxDone false psf13_k03525 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k03526 : PnxKey :=
  (5,67926254,15,6931629653605185784285495190364049096117928920168330323435716608,6931629634970735370237307728697625195872669888510931284197706897,[67926253, 18481, 16411, 9157, 8053, 6277, 5323, 4597, 3001, 2887, 1933, 1801, 1291, 1153, 631])

theorem psf13_t03526 : pnxDone false psf13_k03526 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k03527 : PnxKey :=
  (5,78713162,15,8032394793167808315194059841396684211546822906303486692395319296,8032394755368849847904452109089192833422069709701389877085259891,[78713161, 18481, 16411, 9157, 8053, 6277, 5323, 4597, 3001, 2887, 1933, 1801, 1291, 1153, 631])

theorem psf13_t03527 : pnxDone false psf13_k03527 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k03528 : PnxKey :=
  (5,102725438,15,5820522564869954296277495765689351434343508800080318674501632,5820522520194633492487242977206650405337902854187815194226209,[102725437, 18481, 16411, 9157, 8053, 6277, 5323, 4597, 3001, 2887, 1933, 1291, 1153, 631])

theorem psf13_t03528 : pnxDone false psf13_k03528 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k03529 : PnxKey :=
  (5,85614038,15,8736604352871511389384195883602614482280612813055674932324728832,8736604302812144872223351708787182258412192184135910606533539709,[85614037, 18481, 16411, 9157, 8053, 6277, 5323, 4597, 3001, 2887, 1933, 1801, 1291, 1153, 631])

theorem psf13_t03529 : pnxDone false psf13_k03529 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k03530 : PnxKey :=
  (5,66568562,15,204092798979431702675640917408171848739337542745604489216,204092798492045074949585994502144198791609202783681587511,[66568561, 16411, 9157, 8053, 6277, 5323, 4597, 3001, 2887, 1933, 1291, 1153, 631])

theorem psf13_t03530 : pnxDone false psf13_k03530 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k03531 : PnxKey :=
  (5,77900162,15,7949431069136379464810922888593384846349336211253535202314551296,7949431032781833524937445402324071216613280568769823311762038391,[77900161, 18481, 16411, 9157, 8053, 6277, 5323, 4597, 3001, 2887, 1933, 1801, 1291, 1153, 631])

theorem psf13_t03531 : pnxDone false psf13_k03531 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

#print axioms psf13_t03518
#print axioms psf13_t03517
#print axioms psf13_t03519
#print axioms psf13_t03520
#print axioms psf13_t03521
#print axioms psf13_t03522
#print axioms psf13_t03523
#print axioms psf13_t03524
#print axioms psf13_t03525
#print axioms psf13_t03526
#print axioms psf13_t03527
#print axioms psf13_t03528
#print axioms psf13_t03529
#print axioms psf13_t03530
#print axioms psf13_t03531

end FiveSeedForest
