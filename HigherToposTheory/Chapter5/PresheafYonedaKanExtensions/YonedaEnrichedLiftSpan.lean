module

public import HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.SmallCoherentNerveUniverse
public import HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.PrintedYoneda
import HigherToposTheory.Chapter4.CoherentNerveUnitEquivalence
import HigherToposTheory.Chapter4.NerveFunctorInvariance

public section

open CategoryTheory EnrichedCategory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory.YonedaEnrichedLiftSpan

noncomputable section

open SimplicialCategoryUniverse (nerveLiftIso)

abbrev C (A : SSet.{u}) := SimplicialCategoryUniverse.lift.{u,w} (realizationSingularCategory A)

abbrev T (A : SSet.{u}) := cgRealizationEnrichment (C.{u,w} A)

abbrev E (A : SSet.{u}) := cgSingularEnrichmentFunctor.obj (T.{u,w} A)

abbrev S (A : SSet.{u}) := (SSet.uliftFunctor.{w,u}).obj A

/-- The original topological-nerve unit, lifted in the simplicial direction. -/
def liftedUnit (A : SSet.{u}) :
    S.{u,w} A ⟶ simplicialNerveFunctor.obj (C.{u,w} A) :=
  (SSet.uliftFunctor.{w,u}).map (topologicalCoherentRealizationAdjunction.unit.app A) ≫
    (nerveLiftIso.{u,w} (realizationSingularCategory A)).hom

/-- The actual enriched unit of the realization–singular adjunction on the
lifted original enriched category. -/
abbrev β (A : SSet.{u}) : C.{u,w} A ⟶ E.{u,w} A := cgEnrichmentUnit _

/-- The larger realization maps to the same topological category via its
actual topological nerve adjunction. -/
def α (A : SSet.{u}) : realizationSingularCategory (S.{u,w} A) ⟶ E.{u,w} A :=
  cgSingularEnrichmentFunctor.map ((topologicalCoherentRealizationAdjunction.homEquiv _ _).symm
    (liftedUnit.{u,w} A ≫ simplicialNerveFunctor.map (β.{u,w} A)))

/-- Both enrichments describe the actual same original map to the receiving
nerve, with a strict equation supplied by the adjunction. -/
theorem comparison (A : SSet.{u}) :
    topologicalCoherentRealizationAdjunction.unit.app (S.{u,w} A) ≫ simplicialNerveFunctor.map (α.{u,w} A) =
      liftedUnit.{u,w} A ≫ simplicialNerveFunctor.map (β.{u,w} A) := by
  let t := topologicalCoherentRealizationAdjunction
  let r := liftedUnit.{u,w} A ≫ simplicialNerveFunctor.map (β.{u,w} A)
  exact (t.homEquiv_unit _ _ ((t.homEquiv _ _).symm r)).symm.trans (Equiv.apply_symm_apply _ _)

private instance lift_kanHom (A : SSet.{u}) (x y : C.{u,w} A) :
    (x ⟶[SSet.{max u w}] y).KanComplex :=
  (kanComplex_ulift_iff _).2 (rsKan A _ _)

private instance receiving_kanHom (A : SSet.{u}) (x y : E.{u,w} A) :
    (x ⟶[SSet.{max u w}] y).KanComplex :=
  singularEnrichmentHom_kanComplex (T.{u,w} A) x y

theorem β_isGeometricEquivalence (A : SSet.{u}) :
    SimplicialFunctor.IsGeometricEquivalence (β.{u,w} A) :=
  cgEnrichmentUnit_isGeometricEquivalence _

/-- The comparisons preserve the actual mapping spaces. No comparison between
the chosen topological realizations at different universes is needed. -/
theorem α_isGeometricEquivalence (A : SSet.{u}) :
    SimplicialFunctor.IsGeometricEquivalence (α.{u,w} A) := by
  let : ∀ x y : realizationSingularCategory (S.{u,w} A), (x ⟶[SSet.{max u w}] y).KanComplex :=
    rsKan (S.{u,w} A)
  apply (SimplicialFunctor.isGeometricEquivalence_iff_coherentNerve _).2
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  have hβ := ((SimplicialFunctor.isGeometricEquivalence_iff_coherentNerve _).1
    (β_isGeometricEquivalence.{u,w} A)).categoricalEquivalences
  have hL : categoricalEquivalences (liftedUnit.{u,w} A) :=
    categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_uliftFunctor_map
        (topologicalCoherentRealizationUnit_isCategoricalEquivalence A).categoricalEquivalences)
      (categoricalEquivalences.of_isIso (nerveLiftIso.{u,w} (realizationSingularCategory A)).hom)
  apply categoricalEquivalences.of_precomp _ _
    (topologicalCoherentRealizationUnit_isCategoricalEquivalence (S.{u,w} A)).categoricalEquivalences
  rw [comparison]
  exact categoricalEquivalences.comp_mem _ _ hL hβ

end

end HigherToposTheory.YonedaEnrichedLiftSpan
