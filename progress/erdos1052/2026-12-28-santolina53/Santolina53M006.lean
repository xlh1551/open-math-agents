import Santolina53M005

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t01155 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t01154_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t01154 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01154_batch.1

theorem psf13_t01165 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01154_batch.2.1

theorem psf13_t01157 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01154_batch.2.2.1

theorem psf13_t01167 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01154_batch.2.2.2.1

theorem psf13_t01173 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01154_batch.2.2.2.2.1

theorem psf13_t01171 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01154_batch.2.2.2.2.2.1

theorem psf13_t01159 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01154_batch.2.2.2.2.2.2.1

theorem psf13_t01161 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01154_batch.2.2.2.2.2.2.2.1

theorem psf13_t01163 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01154_batch.2.2.2.2.2.2.2.2.1

theorem psf13_t01169 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01154_batch.2.2.2.2.2.2.2.2.2.1

theorem psf13_t01179 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01154_batch.2.2.2.2.2.2.2.2.2.2

def psf13_k01152 : PnxKey :=
  (5,46094,17,631875741944710770023759570297316473091349336633114624,631866249201377941020390075858031575206220442054741757,[46093, 9241, 8053, 6793, 5323, 4663, 4597, 3001, 1933, 1291, 1153, 373, 241, 73])

theorem psf13_t01152 : pnxDone false psf13_k01152 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k01153 : PnxKey :=
  (5,42194,17,9611143327913331024111748878639884848741132358064799744,9611018211536748681836459574893217117610405671253703567,[42193, 9241, 8053, 6793, 5323, 4663, 4597, 3001, 1933, 1291, 1213, 1153, 373, 241])

theorem psf13_t01153 : pnxDone false psf13_k01153 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

theorem psf13_t01156 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01154 psf13_t01155

theorem psf13_t01158 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01156 psf13_t01157

theorem psf13_t01160 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01158 psf13_t01159

theorem psf13_t01162 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01160 psf13_t01161

theorem psf13_t01164 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01162 psf13_t01163

theorem psf13_t01166 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01164 psf13_t01165

theorem psf13_t01168 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01166 psf13_t01167

theorem psf13_t01170 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01168 psf13_t01169

theorem psf13_t01172 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01170 psf13_t01171

theorem psf13_t01174 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01172 psf13_t01173

theorem psf13_t01175 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t01151 (pnx_cons psf13_t01152 (pnx_cons psf13_t01153 (pnx_nil false))))
    decide +kernel

theorem psf13_t01176 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01174 psf13_t01175

theorem psf13_t01177 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t01149 (pnx_cons psf13_t01150 (pnx_nil false)))
    decide +kernel

theorem psf13_t01178 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01176 psf13_t01177

theorem psf13_t01180 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01178 psf13_t01179

def psf13_k01181 : PnxKey :=
  (4,208658,16,730218987028606916087171697948043048853707908209447304981118976,730217705033531804354950191735381166674733609972853625189569081,[208657, 22153, 9241, 9157, 6793, 5323, 4663, 4597, 4027, 3001, 1933, 1291, 1213, 1153, 373, 73])

theorem psf13_t01181 : pnxDone false psf13_k01181 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k01182 : PnxKey :=
  (5,22154,17,6999228274427475867928434684175877625516593339398604455936,6999182442403663452682860870279415758559303836640374442289,[22153, 9241, 9157, 6793, 5323, 4663, 4597, 4027, 3001, 1933, 1291, 1213, 1153, 373, 73])

theorem psf13_t01182 : pnxDone false psf13_k01182 = true :=
  by
    apply pyt_done (pnx_cons psf13_t01181 (pnx_nil false))
    decide +kernel

#print axioms psf13_t01155
#print axioms psf13_t01154_batch
#print axioms psf13_t01154
#print axioms psf13_t01165
#print axioms psf13_t01157
#print axioms psf13_t01167
#print axioms psf13_t01173
#print axioms psf13_t01171
#print axioms psf13_t01159
#print axioms psf13_t01161
#print axioms psf13_t01163
#print axioms psf13_t01169
#print axioms psf13_t01179
#print axioms psf13_t01152
#print axioms psf13_t01153
#print axioms psf13_t01156
#print axioms psf13_t01158
#print axioms psf13_t01160
#print axioms psf13_t01162
#print axioms psf13_t01164
#print axioms psf13_t01166
#print axioms psf13_t01168
#print axioms psf13_t01170
#print axioms psf13_t01172
#print axioms psf13_t01174
#print axioms psf13_t01175
#print axioms psf13_t01176
#print axioms psf13_t01177
#print axioms psf13_t01178
#print axioms psf13_t01180
#print axioms psf13_t01181
#print axioms psf13_t01182

end FiveSeedForest
