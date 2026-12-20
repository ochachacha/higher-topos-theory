# Hub #2964 original functor-category accessibility checkpoint

HTT Proposition 5.4.4.3, April 9, 2017, printed p. 434 and PDF p. 452.
The continuation starts at Book `79bed89f28ddc4a9c2d58898710fd15156354647`,
tree `8b8d551928b18f15f76c8eea4c4b5b657b8cdbc8`, and uses the transport
and generation checkpoint below. The Mathlib and Shared pins are
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and
`add9228c0df77a23adcc9653d123929c556bdde1` with Lean 4.36.0.

## Sharp-rank assembly and equivalence

- `exists_sharpCardinalForSmallShape` picks a single regular `τ` in the
  universe of small shapes and values. The original `K` is `τ`-small,
  `κ < τ`, and the strict cardinal-power bound holds. Cardinal lifting
  connects the relative compact-generator theorem to the ambient-cardinal
  bound of HTT 5.4.4.2. It preserves the compact subcomplex and the colimit
  indexing bound.
- `exists_sharpRank_smallModel_compactGeneratorFunctors` takes a
  literal Ind-equivalence to arbitrary original `C`. It applies #2990's
  small model of `C^τ` and postcomposes on the original `K`.
  `range_ihom_map_fullSubcategory` identifies this original generator
  inclusion as full.
- `smallGeneration_of_sharpRank` applies the verified strict-fiber
  transport to the original `C` and its literal compact inclusion.
  The small reindexing uses the inverse of a categorical equivalence of
  commas with a small degreewise model in a presheaf category. Its leg
  into the original comma is cofinal. The original cone restricts to
  the composite with the original generator projection and has exactly
  the original point as apex. The canonical evaluations into the original
  target slices are cofinal.
- `exists_indExtension_of_smallModel_compactGeneratorFunctors` extends
  the small generator model along the actual Yoneda corestriction. The
  composite of the extension with Yoneda equals the categorical model
  map followed by the original functor-category inclusion.
  `exists_sharpRank_indEquivalence_functor_of_densityFiltered` then gives
  the Ind-equivalence to the actual `(ihom K).obj C` at that `τ`.
  It checks full faithfulness of the actual restriction, its vertexwise
  compactness, and generation from the reindexed original cone.

The input shape is an arbitrary simplicial set degreewise small in the
value universe. The theorem proves the original functor-category statement
with the dependency `OriginalCommaIndicesFiltered` at the two ranks
where it is used. [Official HTT PDF](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=452)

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

## First open proof

The frozen #2982 continuation proves the zigzag over the original
lifted opposite base for the coherent-model apex. It identifies both
endpoints of the cylinder connecting that model to the supplied presheaf
`X`. The first remaining proof is that its vertical edge at each
original source vertex is the invertible coherent-nerve edge of the
weak equivalence of Kan complexes on that component. Pointwise
reflection of equivalences then gives the presheaf equivalence and
transports the zigzag to `X`.

`exists_sharpRank_indEquivalence_functor_of_classifierComparison`
consumes precisely that last comparison, between the opposite of
`printedYonedaDensityProjection A X` and the pullback of
`pointedSpacesProjection` along `printedPresheafMap A X`. The ledger
entry stays blocked until the comparison is available for every
original presheaf.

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

The continuation imports the frozen #2985 tree
`f1454d3b2ec0e92c2da0535fd31a51f8f9b32a8d` and verified #2990 tree
`fe8f4e70e391b7156f81f66c12c40ba0c2eb3b90`. It uses #2990's checked
compatibility build of the #2988 criterion and the exact #2982
recognition from `0f165786d024372af60062eeb4f26c1dfcdfda3a`. The newer
#2982 partial comparison supplies the blocker record. Each proof packet
retains its own files.

Run `bash Staged/2964/replay.sh` from this worktree to check the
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
[Hub #2982](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2982) ·
[Hub #2985](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2985) ·
[Hub #2988](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2988) ·
[Hub #2990](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2990)
