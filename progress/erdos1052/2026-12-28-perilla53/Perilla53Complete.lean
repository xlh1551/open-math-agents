import Perilla53Search

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

def psf13_k00039 : PnxKey :=
  (4,561374,16,469209929657856012220158251768222177928952271043976100839424,469209343733211627309098201360429513021909557199683969687789,[561373, 22153, 8053, 6277, 5323, 4621, 4597, 3343, 3001, 1933, 1291, 1213, 1153, 373, 241])

theorem psf13_t00039 : pnxDone false psf13_k00039 = true :=
  by
    apply prl_done (pnx_nil false)
    decide +kernel

def psf13_k00040 : PnxKey :=
  (5,22154,17,1671651218202001208537490231159041058009388663309336576,1671646152950480881940019314611754420482279397334696547,[22153, 8053, 6277, 5323, 4621, 4597, 3343, 3001, 1933, 1291, 1213, 1153, 373, 241])

theorem psf13_t00040 : pnxDone false psf13_k00040 = true :=
  by
    apply prl_done (pnx_cons psf13_t00039 (pnx_nil false))
    decide +kernel

def psf13_k00041 : PnxKey :=
  (5,46094,17,2867393498783597862601967350156095327553080380096512,2867317586535987790634681500191688542851251110351109,[46093, 8053, 6277, 5323, 4621, 4597, 3343, 3001, 1933, 1291, 1153, 373, 241])

theorem psf13_t00041 : pnxDone false psf13_k00041 = true :=
  by
    apply prl_done (pnx_nil false)
    decide +kernel

theorem psf13_t00139 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply prl_block (pnx_cons psf13_t00040 (pnx_cons psf13_t00041 (pnx_nil false)))
    decide +kernel

#print axioms psf13_t00039
#print axioms psf13_t00040
#print axioms psf13_t00041
#print axioms psf13_t00139

end FiveSeedForest
