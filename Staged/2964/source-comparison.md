# Hub #2964 transport and generation checkpoint

HTT Proposition 5.4.4.3, April 9, 2017, printed p. 434 and PDF p. 452.
The Book base is `163f699f8913414a48590ddf334d4352f98c4f52`, tree
`d806d0e2ab08b7f4581b85ec504684ba73d3ed43`. The Book's Mathlib,
Shared and toolchain pins are unchanged.

## Original maps verified

- The pullback of the arrow endpoint bifibration uses the target coordinate
  first. After taking the opposite and exchanging the factors, the
  Cartesian-edge criterion identifies the source projection of every
  coCartesian edge as invertible in the homotopy category.
- For every original edge `e : Δ[1] ⟶ K` and transport `t`, the proof
  uses `t.family`, the section evaluation into the pullback over `e`.
  Base change reflects coCartesian edges of the original family. The
  cylinder restricted at its minimum has ambient map
  `a ≫ endpointAmbientSource i F e 1`. The maximum has ambient map
  `t.diagram ≫ endpointAmbientSource i F e 0`. Thus the endpoint maps
  represent the same function-space isomorphism class.
- `isColimitDiagram_strictFiber_iff` compares the entire given cone to
  its ambient source cone. The thin comma comparison is over the
  ambient source map. A marked ambient colimit lifts with its exact
  apex and gives a comparison between initial objects of the same
  undercategory. The strict-fiber equivalence carries this colimit
  comparison back to the original cone.
- The original walking-arrow fixture has a constant diagram of shape
  `Δ[1]` in the initial strict fiber of the restricted family. The
  `τ`-small `κ`-filtered cone is colimiting in both strict fibers
  under the chosen transport. Its ambient source remains the minimum
  and its arrow target changes from the minimum to the maximum.
- `hasMarkedColimit_compactObjects` applies the relative Book #937
  marked-apex result to the given colimit cone. The checked source
  `CompactColimits.lean` agrees byte for byte between reviewed
  `aa5e360aadf0086de7f2d653c42f8011edb5b1d5` and Book #937
  `0a7fad7b02d8825749c9c5cc2ec7a0b5d14d22c0`.
- `filtered_joinDiagramComma_of_compactObjectPresentations` feeds both
  fiber colimit existence and transport to the original section-space
  comparison. Given the indicated small compact presentations of the
  original values, it proves filteredness of the literal comma,
  cofinality of each literal evaluation and the colimit property of
  the original canonical cone. The vertexwise compactness theorem
  applies to the actual diagram point in the original functor category.

## Smallness and Ind

- The Book proof shows degreewise smallness of the actual function space
  on degreewise small parameters and generators, and transports a
  supplied small categorical model by literal postcomposition.
- The staged fixed-vertex argument applies the #2961 small-label
  comparison to the two transpositions of the actual functor comma.
  It gives a small model of the literal Ind-Yoneda functor comma, and
  a cofinal small reindexing of the original canonical cone when a
  small model of the compact generators is supplied.
- The #2974 closure gives relative small filtered colimits in printed
  Ind and, pointwise, in its original functor category. With #2981 the
  original density cone lifts along the Ind inclusion. Its tip in Ind
  is the original vertex and its projection is the full original
  presheaf cone.
- The density index is filtered under the comparison in #2982, using
  exact source blob `a67254b026a7abc384561a929a8b62d02f96477d`. The
  comparison is the covariant zigzag between the opposite of the
  literal density projection and the pointed-spaces pullback along
  `printedPresheafMap`, over the lifted original opposite base.
  The current #2982 handoff still assumes that comparison. The
  transport and compactness statements keep the cardinal universe
  and colimit indexing universe independent of the ambient simplicial
  universe. The literal evaluation result uses the current 5.4.4.2
  bound with cardinals in the ambient simplicial universe.

## Remaining source clauses

The sharp-rank stage presentation and a bound on stage representatives
do not yet give a small categorical model of the full compact subcategory
for arbitrary accessible input. That step needs the mapping-space bound
and the rank-change assembly from an actual accessibility presentation.
The final direction of HTT 5.4.2.2 used here also needs an equivalence
from the printed Ind construction to the functor category, using the
small fully faithful compact generators and the verified original cones.
The ledger entry stays blocked.

## Exact replay and provenance

The archived cofinality SHA-256 manifest and replay tree were checked
before proof development. The new staged manifest identifies hashes and
paths for the selected prerequisite modules. It points to the moved Book
cache and reuses read-only exact artifacts from #2946, #2961, #2967,
#2974, #2981 and #2982. The alternate Shared artifact path used by the
staged axiom traversal is pinned to the same `add9228c0` source commit.
The worktree's read-only index was replaced for staging and replay by
temporary indexes in this directory. The local checkpoint branch
records both the pinned-base proof and the staged continuation.

Run `bash .lake/2964-handoff/replay.sh` from this worktree to check the
Book, the public import, the original-map witnesses, both axiom audits
and the official PDF ledger. The staged proof imports its selected
prerequisites through the replay, alongside the warning-fatal default
Book gate on the confirmed base.

[Hub goals](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/blob/main/README.md#current-project-goals) ·
[Hub #2964](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2964) ·
[Hub #2737](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2737) ·
[Book #937](https://github.com/higher-category-formalization/higher-topos-theory/pull/937) ·
[Hub #2974](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2974) ·
[Hub #2981](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2981) ·
[Hub #2982](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2982)
