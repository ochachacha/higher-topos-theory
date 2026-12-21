module

public import HigherToposTheory.Chapter4.OrdinaryNerveCocones
public import HigherToposTheory.Chapter4.OrdinaryNerveUniverse
public import HigherToposTheory.Chapter5.AbelianGroupIndCompletion
public import HigherToposTheory.Chapter5.Filtered
public import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
import all HigherToposTheory.Chapter5.AbelianGroupIndCompletion
import Mathlib.CategoryTheory.Whiskering
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer
import Mathlib.Data.Set.Finite.Lattice

/-!
# Small filtered presentations of abelian groups

For the abelian-group comparison used in [HTT Warning 5.3.5.16]
(https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=428) (April 2017, printed p. 410),
we replace the finitely generated submodules in the usual directed system with
objects of the chosen small category of generators. The counit of the small-model
equivalence transports the actual inclusion maps and the colimit cocone. The
resulting simplicial cocone is a colimit diagram in the ordinary nerve of the
ambient category, modeled in `SSet.{1}`. Its actual indexing nerve is filtered
and degreewise small in universe zero.
-/

public section

open CategoryTheory Limits
open scoped Simplicial

namespace HigherToposTheory.AbelianGroupSmallFilteredPresentation

noncomputable section

/-- The ambient ordinary category of abelian groups for the nerve comparison. -/
abbrev Ab := AsSmall.{1} (ModuleCat.{0} ℤ)

/-- The ordinary inclusion underlying the comparison's lifted nerve map. -/
abbrev generatorInclusion : AsSmall.{1} (FGModuleRepr ℤ) ⥤ Ab :=
  AsSmall.down ⋙ (FGModuleRepr.embed ℤ ⋙ AbelianGroupIndCompletion.inclusion ℤ) ⋙ AsSmall.up

/-- The original small poset of finitely generated submodules of `A`. -/
abbrev Stages (A : ModuleCat.{0} ℤ) := AbelianGroupIndCompletion.FGSubmodules ℤ A

/-- The same index category in the universe of the target nerve. -/
abbrev Index (A : ModuleCat.{0} ℤ) := AsSmall.{1} (Stages A)

/-- The nerve of the actual raised index is filtered: the original directed
poset has upper bounds for finite subsets, including the empty subset. -/
theorem index_isKappaFiltered (A : ModuleCat.{0} ℤ) :
    IsKappaFiltered (nerve (Index A)) Cardinal.aleph0.{1} := by
  apply (isKappaFiltered_iff_of_iso (nerveAsSmallIso.{0, 0, 1} (Stages A)) _).1
  apply (isKappaFiltered_iff_shared _ _).2
  apply (LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff (nerve (Stages A)) _).2
  apply (isKappaFiltered_iff_shared _ _).1
  apply (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2
  intro S hS
  let : Finite S := (hasCardinalLT_aleph0_iff S).1 hS
  exact (Set.toFinite S).bddAbove

/-- In every degree the raised index nerve is still small in universe zero. -/
theorem index_degreewiseSmall (A : ModuleCat.{0} ℤ) (n : SimplexCategoryᵒᵖ) :
    Small.{0} ((nerve (Index A)).obj n) :=
  Small.mk' ((CategoryTheory.Iso.toEquiv
    ((nerveAsSmallIso.{0, 0, 1} (Stages A)).app n)).symm.trans Equiv.ulift)

abbrev reprEquiv : FGModuleRepr ℤ ≌ FGModuleCat.{0} ℤ :=
  (FGModuleRepr.embed ℤ).asEquivalence

/-- The small diagram: use the chosen representative of each finitely generated
submodule and apply the inverse equivalence to each inclusion. -/
@[expose]
def representatives (A : ModuleCat.{0} ℤ) : Stages A ⥤ FGModuleRepr ℤ :=
  AbelianGroupIndCompletion.submoduleDiagram ℤ A ⋙ reprEquiv.inverse

/-- On every arrow, the represented map agrees with the original submodule
inclusion via the counit. -/
def representativesIso (A : ModuleCat.{0} ℤ) :
    representatives A ⋙ FGModuleRepr.embed ℤ ≅
      AbelianGroupIndCompletion.submoduleDiagram ℤ A :=
  Functor.isoWhiskerLeft (AbelianGroupIndCompletion.submoduleDiagram ℤ A) reprEquiv.counitIso

/-- The diagram of small representatives in the universe of the target nerve. -/
abbrev liftedRepresentatives (A : ModuleCat.{0} ℤ) : Index A ⥤ AsSmall.{1} (FGModuleRepr ℤ) :=
  asSmallLift (representatives A)

def representativeModuleIso (A : ModuleCat.{0} ℤ) :
    (representatives A ⋙ FGModuleRepr.embed ℤ) ⋙ AbelianGroupIndCompletion.inclusion ℤ ≅
      AbelianGroupIndCompletion.submoduleDiagram ℤ A ⋙ AbelianGroupIndCompletion.inclusion ℤ :=
  Functor.isoWhiskerRight (representativesIso A) _

@[expose]
def representativeModuleCocone (A : ModuleCat.{0} ℤ) :
    Cocone ((representatives A ⋙ FGModuleRepr.embed ℤ) ⋙ AbelianGroupIndCompletion.inclusion ℤ) :=
  (Cocone.precompose (representativeModuleIso A).hom).obj
    (AbelianGroupIndCompletion.submoduleCocone ℤ A)

/-- The representative cocone in the actual ordinary ambient category. -/
@[expose]
def representativeCocone (A : ModuleCat.{0} ℤ) :
    Cocone (liftedRepresentatives A ⋙ generatorInclusion) :=
  AsSmall.up.mapCocone ((representativeModuleCocone A).whisker AsSmall.down)

@[simp]
theorem representativeCocone_pt (A : ModuleCat.{0} ℤ) :
    (representativeCocone A).pt = AsSmall.up.obj A := by
  exact congrArg (AsSmall.up (C := ModuleCat.{0} ℤ)).obj
    (show (AbelianGroupIndCompletion.submoduleCocone ℤ A).pt = A from rfl)

/-- The leg is the represented module's counit isomorphism followed by its
submodule inclusion, lifted to the ambient category. -/
theorem representativeCocone_leg (A : ModuleCat.{0} ℤ) (S : Index A) :
    (representativeCocone A).ι.app S = (AsSmall.up : ModuleCat.{0} ℤ ⥤ Ab).map
      ((AbelianGroupIndCompletion.inclusion ℤ).map ((representativesIso A).hom.app (AsSmall.down.obj S)) ≫
        (AbelianGroupIndCompletion.submoduleCocone ℤ A).ι.app (AsSmall.down.obj S)) := by
  simp only [representativeCocone, Functor.mapCocone_ι_app, Cocone.whisker,
    representativeModuleCocone, Cocone.precompose, representativeModuleIso,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    NatTrans.comp_app]
  rfl

/-- Universality of the transported cocone, on the actual represented diagram. -/
def representativeCoconeIsColimit (A : ModuleCat.{0} ℤ) :
    IsColimit (representativeCocone A) := by
  let h : IsColimit (representativeModuleCocone A) :=
    (IsColimit.precomposeHomEquiv (representativeModuleIso A)
      (AbelianGroupIndCompletion.submoduleCocone ℤ A)).symm
      (AbelianGroupIndCompletion.submoduleCoconeIsColimit ℤ A)
  let e : ModuleCat.{0} ℤ ≌ Ab := AsSmall.equiv
  letI : e.functor.IsEquivalence := e.isEquivalence_functor
  exact isColimitOfPreserves e.functor (h.whiskerEquivalence
    (AsSmall.equiv (C := Stages A)).symm)

/-- The actual right cone in the ordinary nerve of the ambient category. -/
def presentation (A : ModuleCat.{0} ℤ) :
    simplicialJoin (nerve (Index A)) Δ[0] ⟶ nerve Ab :=
  nerveCoconeDiagram (representativeCocone A)

/-- Its base factors through the ordinary nerve of the chosen generator inclusion. -/
theorem presentation_base (A : ModuleCat.{0} ℤ) :
    simplicialJoinInl _ _ ≫ presentation A =
      nerveMap (liftedRepresentatives A) ≫ nerveMap generatorInclusion :=
  nerveCoconeDiagram_inl _

/-- The base factors through the universe-lifted small generator nerve. The
parenthesized composite is the defining expression for
`AbelianGroupInfinityIndComparison.inclusionNerve`. -/
theorem presentation_base_lifted (A : ModuleCat.{0} ℤ) :
    simplicialJoinInl _ _ ≫ presentation A =
      (nerveAsSmallIso.{0, 0, 1} (Stages A)).inv ≫
        SSet.uliftFunctor.{1, 0}.map (nerveMap (representatives A)) ≫
          ((nerveAsSmallIso.{0, 0, 1} (FGModuleRepr ℤ)).hom ≫ nerveMap generatorInclusion) := by
  rw [presentation_base, ← Category.assoc (SSet.uliftFunctor.{1, 0}.map _),
    nerveAsSmallIso_naturality]
  simp only [Iso.inv_hom_id_assoc, Category.assoc]

/-- The apex is the vertex of `A` itself. -/
theorem presentation_apex (A : ModuleCat.{0} ℤ) :
    simplicialJoinInr _ _ ≫ presentation A =
      SSet.yonedaEquiv.symm (nerveEquiv.symm (AsSmall.up.obj A)) :=
  (nerveCoconeDiagram_inr (representativeCocone A)).trans (by rw [representativeCocone_pt])

/-- The transported ordinary cocone is a colimit in the ordinary nerve. -/
theorem presentation_isColimit (A : ModuleCat.{0} ℤ) : IsColimitDiagram (presentation A) :=
  (isColimitDiagram_nerveCoconeDiagram_iff _).2 ⟨representativeCoconeIsColimit A⟩

end

end HigherToposTheory.AbelianGroupSmallFilteredPresentation
