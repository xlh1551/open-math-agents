#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d "${TMPDIR:-/tmp}/aspen-ruellia.XXXXXXXX")
echo "Fresh build in $work"
for folder in aspen-portable beech holly ivy linden sorrel acacia laurel magnolia nettle oleander peony rose sage thyme ulex violet wattle xyris yarrow zinnia aralia bay camellia dahlia edelweiss fern gardenia hibiscus iris jade kalmia lantana myrtle nerine orchid poppy quill reed sedge tansy umber vervain woodruff xenon yucca zephyr anise basil cassia dill endive fennel ginger hyssop indigo jasmine kerria lotus meadowsweet narcissus oregano parsley quinoa rue saffron tarragon ulmus valerian wisteria xanthium ylang zamia aster berberis crocus daffodil elder freesia gorse heather ixora jacaranda kale larkspur marigold nolana osmanthus primrose quercus ranunculus senna silene snowdrop spirea starwort sundew sweetpea sycamore tamarisk thistle tulip ursinia verbena wallflower wintergreen xeranthemum yellowwood zelkova amaranth bellflower calendula dogwood eustoma foxglove gladiolus hawthorn impatiens jonquil knautia lupine mimosa nasturtium oxalis petunia queenflower redbud salvia tuberose uvularia veronica waterlily xylosma yam zizia aconite borage celandine delphinium euphorbia fuchsia galanthus heliotrope ixia joyweed kunzea lilac mallow nicotiana ostara pansy quamoclit rhubarb scilla tilia urena verbascum wallwort ximenia yacon zantedeschia abelia acanthus balsam camas datura echinacea figwort gentian hellebore iberis jaborosa kalanchoe lobelia muscari nigella orlaya plumeria quassia reseda sedum torenia uncinia vinca watsonia xylopia ypsilandra zauschneria azalea begonia cleome draba echium fritillaria gypsophila hippeastrum indigofera jasione kaempferia leucadendron monarda nymphaea oenothera pachira quillaja rhodora stephanotis trillium urtica vaccinium weigela xanthosoma yushania zabelia allium boronia camassia doronicum euonymus fothergilla gaultheria hebe ilex juncus kolkwitzia lavatera malva nemesia olearia pavonia quisqualis ruellia; do
  (cd "../$folder" && sha256sum -c --status SHA256SUMS)
  if [[ $folder == camellia && ${CAMELLIA_FULL_UPSTREAM:-0} != 1 ]]; then
    mkdir "$work/upstream"
    tar -xJf ../camellia/portable-base.tar.xz -C "$work/upstream"
    (cd "$work/upstream" && sha256sum -c --status SOURCES && bash build.sh)
    export LEAN_PATH="$work/upstream:$LEAN_PATH"
  fi
  (cd "../$folder" && bash replay.sh "$work/$folder")
  export LEAN_PATH="$work/$folder:$LEAN_PATH"
done
if [[ ${CAMELLIA_FULL_UPSTREAM:-0} == 1 ]];then
  bash ../reed/check-index.sh
  bash ../sedge/check-factors.sh
  bash ../parsley/check-index.sh
fi
