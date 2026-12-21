module

public import HigherToposTheory.Chapter5.AbelianGroupSmallFilteredPresentation
public import HigherToposTheory.Chapter4.PointedColimitGeometricConverse
public import HigherToposTheory.Chapter1.DiscreteSpaces
public import HigherToposTheory.Chapter5.AbelianGroupInfinityIndComparison
import all HigherToposTheory.Chapter4.OrdinaryNerveCocones
import all HigherToposTheory.Chapter5.AbelianGroupSmallFilteredPresentation
import HigherToposTheory.Chapter4.PushoutPasting
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter5.AbelianGroupInfinityIndComparison
import all HigherToposTheory.Chapter5.AbelianGroupIndCompletion
import all HigherToposTheory.Chapter4.FilteredPointedRightCones
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Restricted Yoneda on the filtered presentation of an abelian group

The pointwise colimit calculation for the presentation used in
[HTT Warning 5.3.5.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=428)
(April 2017, printed p. 410).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Join CategoryTheory.Prod Simplicial

namespace HigherToposTheory.AbelianGroupRestrictedYonedaColimit

open AbelianGroupSmallFilteredPresentation

noncomputable section

/-- Ordinary evaluation at the included generator, in the ambient category
before the universe lift. -/
abbrev generatorHom (G : FGModuleRepr ℤ) : ModuleCat.{0} ℤ ⥤ Type :=
  Presheaf.restrictedYoneda (AbelianGroupIndCompletion.inclusion ℤ) ⋙
    (evaluation _ _).obj (op ((FGModuleRepr.embed ℤ).obj G))

/-- The actual Hom cocone of the original represented presentation. Its legs
postcompose with the transported submodule inclusions. -/
def generatorHomCocone (A : ModuleCat.{0} ℤ) (G : FGModuleRepr ℤ) :=
  (generatorHom G).mapCocone (representativeModuleCocone A)

/-- Ordinary restricted Yoneda, evaluated at any original generator, preserves
the actual represented colimit. -/
def generatorHomCoconeIsColimit (A : ModuleCat.{0} ℤ) (G : FGModuleRepr ℤ) :
    IsColimit (generatorHomCocone A G) := by
  let h := (IsColimit.precomposeHomEquiv (representativeModuleIso A)
    (AbelianGroupIndCompletion.submoduleCocone ℤ A)).symm
      (AbelianGroupIndCompletion.submoduleCoconeIsColimit ℤ A)
  let h' := AbelianGroupIndCompletion.restrictedYonedaMapIsColimit ℤ h
  exact isColimitOfPreserves ((evaluation _ _).obj (op ((FGModuleRepr.embed ℤ).obj G))) h'

/-- The Hom diagram taking values in constant simplicial sets. -/
abbrev discreteGeneratorHomDiagram (A : ModuleCat.{0} ℤ) (G : FGModuleRepr ℤ) :=
  (((representatives A ⋙ FGModuleRepr.embed ℤ) ⋙ AbelianGroupIndCompletion.inclusion ℤ) ⋙
    generatorHom G) ⋙ SimplicialObject.const (Type 0)

/-- Discretize the same Hom cocone, including its legs. -/
abbrev discreteGeneratorHomCocone (A : ModuleCat.{0} ℤ) (G : FGModuleRepr ℤ) :
    Cocone (discreteGeneratorHomDiagram A G) :=
  (SimplicialObject.const (Type 0)).mapCocone (generatorHomCocone A G)

/-- Discretizing the Hom cocone gives an ordinary simplicial-set colimit. -/
def discreteGeneratorHomCoconeIsColimit (A : ModuleCat.{0} ℤ) (G : FGModuleRepr ℤ) :
    IsColimit (discreteGeneratorHomCocone A G) :=
  isColimitOfPreserves _ (generatorHomCoconeIsColimit A G)

theorem diagramKan (A : ModuleCat.{0} ℤ) (G : FGModuleRepr ℤ) :
    ∀ i, SSet.KanComplex ((discreteGeneratorHomDiagram A G).obj i) := fun _ ↦ (discreteKan _).property

private theorem apexKan (A : ModuleCat.{0} ℤ) (G : FGModuleRepr ℤ) :
    SSet.KanComplex (discreteGeneratorHomCocone A G).pt := (discreteKan _).property

/-- The actual strict nerve cocone of the discretized Hom diagram. -/
def generatorHomNerveCocone (A : ModuleCat.{0} ℤ) (G : FGModuleRepr ℤ) :
    simplicialRightCone ((SSet.uliftFunctor.{1, 0}).obj (nerve (Stages A))) ⟶ spaces.{0} :=
  strictKanCoconeNerve (discreteGeneratorHomCocone A G) (diagramKan A G) (apexKan A G)

/-- Its base is the nerve of the strict constant-simplicial-set diagram. -/
theorem generatorHomNerveCocone_base (A : ModuleCat.{0} ℤ) (G : FGModuleRepr ℤ) :
    simplicialRightConeDiagram.app ((SSet.uliftFunctor.{1, 0}).obj (nerve (Stages A))) ≫
      generatorHomNerveCocone A G = strictKanDiagramNerve (discreteGeneratorHomDiagram A G) (diagramKan A G) :=
  strictKanCoconeNerve_base _ _ _

/-- The geometric test on the literal pointed-spaces pullback of the Hom cocone. -/
theorem generatorHomNerveCocone_geometric (A : ModuleCat.{0} ℤ) (G : FGModuleRepr ℤ) :
    simplicialGeometricWeakEquivalences (pullback.fst
      (pullback.snd pointedSpacesProjection (generatorHomNerveCocone A G))
      (simplicialRightConeDiagram.app ((SSet.uliftFunctor.{1, 0}).obj (nerve (Stages A))))) := by
  apply (simplicialGeometricWeakEquivalences_strictKanCoconePointedBase_iff_colimit_desc
    (discreteGeneratorHomCocone A G) (diagramKan A G) (apexKan A G)).2
  let e := (colimit.isColimit _).coconePointUniqueUpToIso (discreteGeneratorHomCoconeIsColimit A G)
  exact simplicialGeometricWeakEquivalences.of_isIso e.hom

/-- At each original generator, the strict Hom cocone is a colimit in spaces. -/
theorem generatorHomNerveCocone_isColimitDiagram (A : ModuleCat.{0} ℤ) (G : FGModuleRepr ℤ) :
    IsColimitDiagram (generatorHomNerveCocone A G) := by
  let K := (SSet.uliftFunctor.{1, 0}).obj (nerve (Stages A))
  let : FunctorToTypes.Small.{0} K := fun d ↦ by
    change Small.{0} (ULift.{1} ((nerve (Stages A)).obj d))
    infer_instance
  exact (isColimitDiagram_iff_geometric_pointedBaseInclusion (K := K) _).2
    (generatorHomNerveCocone_geometric A G)

open AbelianGroupInfinityIndComparison

abbrev generatorVertex (G : FGModuleRepr ℤ) :=
  printedYonedaEvaluationVertex (A := base) (nerveEquiv.symm G)

abbrev raisedGeneratorHom (G : FGModuleRepr ℤ) : AbelianGroupSmallFilteredPresentation.Ab ⥤ Type :=
  AsSmall.down ⋙ generatorHom G

private theorem generatorVertex_opposite (G : FGModuleRepr ℤ) :
    oppositeBaseIso.inv.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm (op G))) =
      generatorVertex G := by
  apply ULift.ext
  apply (opObjEquiv (X := base) (n := op ⦋0⦌)).injective
  change opObjEquiv ((nerveOpIso FG).hom.app (op ⦋0⦌) (nerveEquiv.symm (op G))) =
    nerveEquiv.symm G
  apply nerveEquiv.injective
  change (opObjEquiv ((nerveOpIso FG).hom.app (op ⦋0⦌) (nerveEquiv.symm (op G)))).obj
    (0 : Fin 1) = G
  rw [nerveOpIso_hom_app_obj, Subsingleton.elim (0 : Fin 1).rev 0]
  rfl

/-- Evaluation at an original generator computes ordinary postcomposition on
whole chains, followed by the discrete-spaces functor. -/
theorem discreteRestrictedYoneda_eval_app (G : FGModuleRepr ℤ) (n : SimplexCategoryᵒᵖ)
    (y : (nerve AbelianGroupSmallFilteredPresentation.Ab).obj n) :
    (discreteRestrictedYoneda ≫ evalAtVertex (generatorVertex G) spaces.{0}).app n y =
      discreteSpaces.{0}.app n (y ⋙ raisedGeneratorHom G) := by
  rw [comp_evalAtVertex]
  let x : ((SSet.uliftFunctor.{1, 0}).obj (nerve FGᵒᵖ)).obj n :=
    ULift.up ((Functor.const _).obj (op G))
  change (uncurry discreteRestrictedYoneda).app n
    ⟨(SSet.const (generatorVertex G)).app n y, y⟩ = _
  have hx : (SSet.const (generatorVertex G)).app n y = oppositeBaseIso.inv.app n x := by
    let v : ((SSet.uliftFunctor.{1, 0}).obj (nerve FGᵒᵖ)) _⦋0⦌ :=
      ULift.up (nerveEquiv.symm (op G))
    have h := SSet.const_comp (X := nerve AbelianGroupSmallFilteredPresentation.Ab)
      v oppositeBaseIso.inv
    rw [generatorVertex_opposite G] at h
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h n) y).symm
  rw [hx, uncurry_discreteRestrictedYoneda_app]
  rfl

/-- The ordinary right-cone extension by the apex and legs of a cocone. -/
abbrev rightConeExtension {I C : Type u} [SmallCategory I] [SmallCategory C]
    {F : I ⥤ C} (c : Cocone F) : OrdinaryRightCone I ⥤ C :=
  coconeJoinExtension ((Functor.const _).obj c)

set_option backward.isDefEq.respectTransparency false in
private theorem presentation_eq (A : ModuleCat.{0} ℤ) :
    presentation A = (OrdinaryRightCone.nerveIso (Index A)).inv ≫
      nerveMap (rightConeExtension (representativeCocone A)) := by
  change nerveCoconeDiagram (representativeCocone A) =
    (OrdinaryRightCone.nerveIso (Index A)).inv ≫ _
  apply (Iso.eq_inv_comp (OrdinaryRightCone.nerveIso (Index A))).2
  simp only [OrdinaryRightCone.nerveIso, Iso.trans_hom, Category.assoc,
    Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom, Iso.symm_hom]
  rw [nerveCoconeDiagram_on_join, Iso.hom_inv_id_assoc]

/-- The nerve map into the category of types, allowing the source to have
morphisms in the larger universe. -/
def typeValuedNerve {C : Type 1} [SmallCategory C] (F : C ⥤ Type) :
    nerve C ⟶ nerve (Type 0) where
  app _ := ↾fun x ↦ x ⋙ F
  naturality _ _ _ := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the actual presentation on the entire ordinary right cone,
including mixed chains, is the nerve of its ordinary Hom extension followed
by the discrete-spaces functor. -/
theorem presentation_eval_eq (A : ModuleCat.{0} ℤ) (G : FGModuleRepr ℤ) :
    presentation A ≫ discreteRestrictedYoneda ≫ evalAtVertex (generatorVertex G) spaces.{0} =
      (OrdinaryRightCone.nerveIso (Index A)).inv ≫
        typeValuedNerve (rightConeExtension (representativeCocone A) ⋙ raisedGeneratorHom G) ≫
          discreteSpaces.{0} := by
  rw [presentation_eq, Category.assoc]
  congr 1
  ext n x
  exact discreteRestrictedYoneda_eval_app G n _

private abbrev L := SSet.uliftFunctor.{1, 0}
private abbrev point₀ := ULift.{0} (Fin 1)
private abbrev point₁ := ULift.{1} (Fin 1)
private abbrev K (A : ModuleCat.{0} ℤ) := L.obj (nerve (Stages A))
private abbrev raisePoint : point₀ ⥤ point₁ := (Functor.const _).obj (ULift.up 0)

private abbrev raiseCone (A : ModuleCat.{0} ℤ) :
    AsSmall.{1} (OrdinaryRightCone (Stages A)) ⥤ OrdinaryRightCone (Index A) :=
  AsSmall.down ⋙ Join.mapPair AsSmall.up raisePoint

private abbrev strictHomExtension (A : ModuleCat.{0} ℤ) (G : FGModuleRepr ℤ) :=
  strictKanDiagram (coconeExtendToRightCone (discreteGeneratorHomCocone A G))
    (coconeExtendToRightCone_kanComplex _ (diagramKan A G) (apexKan A G))

set_option backward.isDefEq.respectTransparency false in
private theorem raiseCone_homExtension (A : ModuleCat.{0} ℤ) (G : FGModuleRepr ℤ) :
    (AsSmall.up : OrdinaryRightCone (Stages A) ⥤ _) ⋙ raiseCone A ⋙
      rightConeExtension (representativeCocone A) ⋙ raisedGeneratorHom G ⋙ discreteKanFunctor =
      strictHomExtension A G := by
  refine CategoryTheory.Functor.ext (fun i ↦ by cases i <;> rfl) ?_
  intro i j f
  cases f using Join.homInduction with
  | left i j f => rfl
  | right i j f =>
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change discreteKanFunctor.map ((generatorHom G).map
      (𝟙 ((representativeModuleCocone A).pt))) = 𝟙 _
    exact (congrArg discreteKanFunctor.map ((generatorHom G).map_id _)).trans
      (discreteKanFunctor.map_id _)
  | edge i j => rfl

set_option backward.isDefEq.respectTransparency false in
private theorem liftedRightCone_right (C : Type) [SmallCategory C] :
    L.map (nerveMap (Join.inclRight C point₀)) ≫ (liftedOrdinaryRightConeIso C).hom =
      (L.map (stdSimplex.isoNerve.{0} 0).inv ≫ (uliftStdIso.{0, 1} ⦋0⦌).hom) ≫
        simplicialRightConePoint.app (L.obj (nerve C)) := by
  simp only [liftedOrdinaryRightConeIso, OrdinaryRightCone.nerveIso,
    Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom, Iso.symm_hom]
  rw [← Category.assoc, ← Functor.map_comp, ← Category.assoc (nerveMap (Join.inclRight C point₀))]
  have h : nerveMap (Join.inclRight C point₀) ≫ (nerveJoinIso C point₀).hom =
      simplicialJoinInr (nerve C) (nerve point₀) :=
    ((Iso.comp_inv_eq (nerveJoinIso C point₀)).1 (nerveJoinIso_inr C point₀)).symm
  have hstd : L.map (simplicialJoinInr (nerve C) (Δ[0] : SSet.{0})) ≫
      (uliftJoinStdIso.{0, 1} (nerve C) ⦋0⦌).hom =
      (uliftStdIso.{0, 1} ⦋0⦌).hom ≫ simplicialRightConePoint.app (L.obj (nerve C)) := by
    change L.map (LeanFormalizations.Quasicategories.simplicialJoinInr (nerve C) (Δ[0] : SSet.{0})) ≫
      (uliftJoinStdIso.{0, 1} (nerve C) ⦋0⦌).hom =
      (uliftStdIso.{0, 1} ⦋0⦌).hom ≫
        LeanFormalizations.Quasicategories.simplicialJoinInr (L.obj (nerve C)) (Δ[0] : SSet.{1})
    rw [uliftJoinStdIso, Iso.trans_hom, ← Category.assoc, uliftJoinIso_inr]
    exact LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 _)
      (uliftStdIso.{0, 1} ⦋0⦌).hom
  rw [h, simplicialJoinInr_naturality, Functor.map_comp, Category.assoc]
  change L.map (stdSimplex.isoNerve.{0} 0).inv ≫
    L.map (simplicialJoinInr (nerve C) (Δ[0] : SSet.{0})) ≫
      (uliftJoinStdIso.{0, 1} (nerve C) ⦋0⦌).hom = _
  rw [hstd, Category.assoc]

private abbrev stageIso (A : ModuleCat.{0} ℤ) := nerveAsSmallIso.{0, 0, 1} (Stages A)

private abbrev raiseConeNerve (A : ModuleCat.{0} ℤ) :
    L.obj (nerve (OrdinaryRightCone (Stages A))) ⟶ nerve (OrdinaryRightCone (Index A)) :=
  (nerveAsSmallIso.{0, 0, 1} _).hom ≫ nerveMap (raiseCone A)

set_option backward.isDefEq.respectTransparency false in
private theorem raiseConeNerve_join (A : ModuleCat.{0} ℤ) :
    (liftedOrdinaryRightConeIso (Stages A)).inv ≫ raiseConeNerve A =
      simplicialRightConeFunctor.map (stageIso A).hom ≫ (OrdinaryRightCone.nerveIso (Index A)).inv := by
  let a := (stageIso A).hom
  let b := (stdSimplex.isoNerve.{1} 0).hom
  have h : UniqueMixedSimplices
      (a ≫ nerveMap (Join.inclLeft (Index A) point₁))
      (b ≫ nerveMap (Join.inclRight (Index A) point₁)) := by
    intro p q x y
    simpa only [Category.assoc] using uniqueMixedSimplices_nerveJoin (Index A) point₁ (x ≫ a) (y ≫ b)
  have hi : (L.map (stdSimplex.isoNerve.{0} 0).inv ≫ (uliftStdIso.{0, 1} ⦋0⦌).hom) ≫
      simplicialRightConePoint.app (K A) ≫ (liftedOrdinaryRightConeIso (Stages A)).inv =
      L.map (nerveMap (Join.inclRight (Stages A) point₀)) := by
    rw [← Category.assoc, ← liftedRightCone_right, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine h.existsUnique.unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · change simplicialRightConeDiagram.app (K A) ≫ _ = _
    rw [← Category.assoc, ← liftedOrdinaryRightConeIso_base,
      Category.assoc (L.map (nerveMap (OrdinaryRightCone.incl (Stages A)))), Iso.hom_inv_id,
      Category.comp_id]
    rfl
  · change simplicialRightConePoint.app (K A) ≫ _ = _
    apply (cancel_epi (L.map (stdSimplex.isoNerve.{0} 0).inv ≫ (uliftStdIso.{0, 1} ⦋0⦌).hom)).1
    rw [← Category.assoc (simplicialRightConePoint.app _), ← Category.assoc, hi]
    have hb : (L.map (stdSimplex.isoNerve.{0} 0).inv ≫ (uliftStdIso.{0, 1} ⦋0⦌).hom) ≫ b =
        (nerveAsSmallIso.{0, 0, 1} point₀).hom ≫
          nerveMap ((AsSmall.down : AsSmall.{1} point₀ ⥤ _) ⋙ raisePoint) := by
      apply (cancel_mono (stdSimplex.isoNerve.{1} 0).inv).1
      exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    exact (show L.map (nerveMap (Join.inclRight (Stages A) point₀)) ≫ raiseConeNerve A =
      ((nerveAsSmallIso.{0, 0, 1} point₀).hom ≫
        nerveMap ((AsSmall.down : AsSmall.{1} point₀ ⥤ _) ⋙ raisePoint)) ≫
          nerveMap (Join.inclRight (Index A) point₁) from rfl).trans
      ((congrArg (· ≫ nerveMap (Join.inclRight (Index A) point₁)) hb.symm).trans
        (Category.assoc _ _ _))
  · change simplicialRightConeDiagram.app (K A) ≫ _ = _
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc,
      OrdinaryRightCone.nerveIso_inv_base]
    rfl
  · change simplicialRightConePoint.app (K A) ≫ _ = _
    rw [← Category.assoc, ← simplicialRightConePoint.naturality]
    change (𝟙 _ ≫ simplicialRightConePoint.app _) ≫ _ = _
    rw [Category.id_comp]
    change simplicialJoinInr (nerve (Index A)) (Δ[0] : SSet.{1}) ≫
      (simplicialJoinBifunctor.map (𝟙 (nerve (Index A)) ×ₘ b) ≫
        (nerveJoinIso (Index A) point₁).inv) = _
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
    exact congrArg (b ≫ ·) (nerveJoinIso_inr (Index A) point₁)

set_option backward.isDefEq.respectTransparency false in
/-- The prescribed evaluation of the presentation is exactly the strict Hom
cocone after reindexing the base, in every simplicial degree. -/
theorem presentation_eval_reindex (A : ModuleCat.{0} ℤ) (G : FGModuleRepr ℤ) :
    simplicialRightConeFunctor.map (nerveAsSmallIso.{0, 0, 1} (Stages A)).hom ≫
      (presentation A ≫ discreteRestrictedYoneda ≫ evalAtVertex (generatorVertex G) spaces.{0}) =
      generatorHomNerveCocone A G := by
  rw [presentation_eval_eq, ← Category.assoc, ← raiseConeNerve_join, Category.assoc]
  change (liftedOrdinaryRightConeIso (Stages A)).inv ≫ _ =
    (liftedOrdinaryRightConeIso (Stages A)).inv ≫ _
  congr 1
  ext n x
  change discreteSpaces.app n ((typeValuedNerve
    (rightConeExtension (representativeCocone A) ⋙ raisedGeneratorHom G)).app n
      ((raiseConeNerve A).app n x)) = ordinaryChainSimplex (x.down ⋙ strictHomExtension A G)
  rw [discreteSpaces_app]
  apply congrArg ordinaryChainSimplex
  change x.down ⋙ ((AsSmall.up : OrdinaryRightCone (Stages A) ⥤ _) ⋙ raiseCone A ⋙
    rightConeExtension (representativeCocone A) ⋙ raisedGeneratorHom G ⋙ discreteKanFunctor) =
    x.down ⋙ strictHomExtension A G
  rw [raiseCone_homExtension]

end

end HigherToposTheory.AbelianGroupRestrictedYonedaColimit
