module

public import HigherToposTheory.Chapter5.AbelianGroupSmallFilteredPresentation
public import HigherToposTheory.Chapter4.PointedColimitGeometricConverse
public import HigherToposTheory.Chapter1.DiscreteSpaces
public import HigherToposTheory.Chapter5.AbelianGroupInfinityIndComparison
import all HigherToposTheory.Chapter4.OrdinaryNerveCocones
import all HigherToposTheory.Chapter5.AbelianGroupSmallFilteredPresentation
import HigherToposTheory.Chapter4.PushoutPasting
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter5.AbelianGroupInfinityIndComparison
import all HigherToposTheory.Chapter5.AbelianGroupIndCompletion
import all HigherToposTheory.Chapter4.FilteredPointedRightCones
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Restricted Yoneda on the filtered presentation of an abelian group

The pointwise colimit calculation for the presentation used in
[HTT Warning 5.3.5.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=428)
(April 2017, printed p. 410). The same calculation proves preservation of
small filtered ordinary colimit cocones by the discrete restricted Yoneda map.
Neither statement identifies that map on generators with printed Yoneda.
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

private theorem strictKanCocone_geometric_of_isColimit {I : Type} [SmallCategory I] [CategoryTheory.IsFiltered I]
    {F : I ⥤ SSet.{0}} {c : Cocone F} (hF : ∀ i, (F.obj i).KanComplex) (hc : c.pt.KanComplex)
    (h : IsColimit c) :
    simplicialGeometricWeakEquivalences (pullback.fst
      (pullback.snd pointedSpacesProjection (strictKanCoconeNerve c hF hc))
      (simplicialRightConeDiagram.app ((SSet.uliftFunctor.{1, 0}).obj (nerve I)))) := by
  apply (simplicialGeometricWeakEquivalences_strictKanCoconePointedBase_iff_colimit_desc c hF hc).2
  let e := (colimit.isColimit _).coconePointUniqueUpToIso h
  exact simplicialGeometricWeakEquivalences.of_isIso e.hom

private theorem strictKanCocone_isColimitDiagram_of_isColimit {I : Type} [SmallCategory I] [CategoryTheory.IsFiltered I]
    {F : I ⥤ SSet.{0}} {c : Cocone F} (hF : ∀ i, (F.obj i).KanComplex) (hc : c.pt.KanComplex)
    (h : IsColimit c) : IsColimitDiagram (strictKanCoconeNerve c hF hc) := by
  let K := (SSet.uliftFunctor.{1, 0}).obj (nerve I)
  let : FunctorToTypes.Small.{0} K := fun d ↦ by
    change Small.{0} (ULift.{1} ((nerve I).obj d))
    infer_instance
  exact (isColimitDiagram_iff_geometric_pointedBaseInclusion (K := K) _).2
    (strictKanCocone_geometric_of_isColimit hF hc h)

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
      (simplicialRightConeDiagram.app ((SSet.uliftFunctor.{1, 0}).obj (nerve (Stages A))))) :=
  strictKanCocone_geometric_of_isColimit (diagramKan A G) (apexKan A G)
    (discreteGeneratorHomCoconeIsColimit A G)

/-- At each original generator, the strict Hom cocone is a colimit in spaces. -/
theorem generatorHomNerveCocone_isColimitDiagram (A : ModuleCat.{0} ℤ) (G : FGModuleRepr ℤ) :
    IsColimitDiagram (generatorHomNerveCocone A G) :=
  strictKanCocone_isColimitDiagram_of_isColimit (diagramKan A G) (apexKan A G)
    (discreteGeneratorHomCoconeIsColimit A G)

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
private theorem nerveCoconeDiagram_eq_extension {I : Type 1} [SmallCategory I]
    {F : I ⥤ AbelianGroupSmallFilteredPresentation.Ab} (c : Cocone F) :
    nerveCoconeDiagram c = (OrdinaryRightCone.nerveIso I).inv ≫
      nerveMap (rightConeExtension c) := by
  apply (Iso.eq_inv_comp (OrdinaryRightCone.nerveIso I)).2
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
private theorem nerveCoconeDiagram_eval_eq {I : Type 1} [SmallCategory I]
    {F : I ⥤ AbelianGroupSmallFilteredPresentation.Ab} (c : Cocone F) (G : FGModuleRepr ℤ) :
    nerveCoconeDiagram c ≫ discreteRestrictedYoneda ≫ evalAtVertex (generatorVertex G) spaces.{0} =
      (OrdinaryRightCone.nerveIso I).inv ≫
        typeValuedNerve (rightConeExtension c ⋙ raisedGeneratorHom G) ≫ discreteSpaces.{0} := by
  rw [nerveCoconeDiagram_eq_extension, Category.assoc]
  congr 1
  ext n x
  exact discreteRestrictedYoneda_eval_app G n _

/-- Evaluation of the actual presentation on the entire ordinary right cone,
including mixed chains, is the nerve of its ordinary Hom extension followed
by the discrete-spaces functor. -/
theorem presentation_eval_eq (A : ModuleCat.{0} ℤ) (G : FGModuleRepr ℤ) :
    presentation A ≫ discreteRestrictedYoneda ≫ evalAtVertex (generatorVertex G) spaces.{0} =
      (OrdinaryRightCone.nerveIso (Index A)).inv ≫
        typeValuedNerve (rightConeExtension (representativeCocone A) ⋙ raisedGeneratorHom G) ≫
          discreteSpaces.{0} :=
  nerveCoconeDiagram_eval_eq (representativeCocone A) G

private abbrev L := SSet.uliftFunctor.{1, 0}
private abbrev point₀ := ULift.{0} (Fin 1)
private abbrev point₁ := ULift.{1} (Fin 1)
private abbrev raisePoint : point₀ ⥤ point₁ := (Functor.const _).obj (ULift.up 0)

private abbrev raiseCone (I : Type) [SmallCategory I] :
    AsSmall.{1} (OrdinaryRightCone I) ⥤ OrdinaryRightCone (AsSmall.{1} I) :=
  AsSmall.down ⋙ Join.mapPair AsSmall.up raisePoint

private abbrev loweredCocone {I : Type} [SmallCategory I]
    {F : AsSmall.{1} I ⥤ AbelianGroupSmallFilteredPresentation.Ab} (c : Cocone F) :=
  (AsSmall.down : AbelianGroupSmallFilteredPresentation.Ab ⥤ ModuleCat.{0} ℤ).mapCocone
    (c.whisker (AsSmall.up : I ⥤ AsSmall.{1} I))

private abbrev discreteHomCocone {I : Type} [SmallCategory I]
    {F : AsSmall.{1} I ⥤ AbelianGroupSmallFilteredPresentation.Ab} (c : Cocone F) (G : FGModuleRepr ℤ) :=
  (SimplicialObject.const (Type 0)).mapCocone ((generatorHom G).mapCocone (loweredCocone c))

private abbrev discreteHomNerveCocone {I : Type} [SmallCategory I]
    {F : AsSmall.{1} I ⥤ AbelianGroupSmallFilteredPresentation.Ab} (c : Cocone F) (G : FGModuleRepr ℤ) :=
  strictKanCoconeNerve (discreteHomCocone c G)
    (fun _ ↦ (discreteKan _).property) (discreteKan _).property

private abbrev strictHomExtension {I : Type} [SmallCategory I]
    {F : AsSmall.{1} I ⥤ AbelianGroupSmallFilteredPresentation.Ab} (c : Cocone F) (G : FGModuleRepr ℤ) :=
  strictKanDiagram (coconeExtendToRightCone (discreteHomCocone c G))
    (coconeExtendToRightCone_kanComplex _ (fun _ ↦ (discreteKan _).property) (discreteKan _).property)

set_option backward.isDefEq.respectTransparency false in
private theorem raiseCone_homExtension {I : Type} [SmallCategory I]
    {F : AsSmall.{1} I ⥤ AbelianGroupSmallFilteredPresentation.Ab} (c : Cocone F) (G : FGModuleRepr ℤ) :
    (AsSmall.up : OrdinaryRightCone I ⥤ _) ⋙ raiseCone I ⋙
      rightConeExtension c ⋙ raisedGeneratorHom G ⋙ discreteKanFunctor = strictHomExtension c G := by
  refine CategoryTheory.Functor.ext (fun i ↦ by cases i <;> rfl) ?_
  intro i j f
  cases f using Join.homInduction with
  | left i j f => rfl
  | right i j f =>
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change discreteKanFunctor.map ((generatorHom G).map
      (𝟙 ((loweredCocone c).pt))) = 𝟙 _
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

private abbrev raiseConeNerve (I : Type) [SmallCategory I] :
    L.obj (nerve (OrdinaryRightCone I)) ⟶ nerve (OrdinaryRightCone (AsSmall.{1} I)) :=
  (nerveAsSmallIso.{0, 0, 1} _).hom ≫ nerveMap (raiseCone I)

set_option backward.isDefEq.respectTransparency false in
private theorem raiseConeNerve_join (I : Type) [SmallCategory I] :
    (liftedOrdinaryRightConeIso I).inv ≫ raiseConeNerve I =
      simplicialRightConeFunctor.map (nerveAsSmallIso.{0, 0, 1} I).hom ≫
        (OrdinaryRightCone.nerveIso (AsSmall.{1} I)).inv := by
  let a := (nerveAsSmallIso.{0, 0, 1} I).hom
  let b := (stdSimplex.isoNerve.{1} 0).hom
  have h : UniqueMixedSimplices
      (a ≫ nerveMap (Join.inclLeft (AsSmall.{1} I) point₁))
      (b ≫ nerveMap (Join.inclRight (AsSmall.{1} I) point₁)) := by
    intro p q x y
    simpa only [Category.assoc] using uniqueMixedSimplices_nerveJoin (AsSmall.{1} I) point₁ (x ≫ a) (y ≫ b)
  have hi : (L.map (stdSimplex.isoNerve.{0} 0).inv ≫ (uliftStdIso.{0, 1} ⦋0⦌).hom) ≫
      simplicialRightConePoint.app (L.obj (nerve I)) ≫ (liftedOrdinaryRightConeIso I).inv =
      L.map (nerveMap (Join.inclRight I point₀)) := by
    rw [← Category.assoc, ← liftedRightCone_right, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine h.existsUnique.unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · change simplicialRightConeDiagram.app (L.obj (nerve I)) ≫ _ = _
    rw [← Category.assoc, ← liftedOrdinaryRightConeIso_base,
      Category.assoc (L.map (nerveMap (OrdinaryRightCone.incl I))), Iso.hom_inv_id,
      Category.comp_id]
    rfl
  · change simplicialRightConePoint.app (L.obj (nerve I)) ≫ _ = _
    apply (cancel_epi (L.map (stdSimplex.isoNerve.{0} 0).inv ≫ (uliftStdIso.{0, 1} ⦋0⦌).hom)).1
    rw [← Category.assoc (simplicialRightConePoint.app _), ← Category.assoc, hi]
    have hb : (L.map (stdSimplex.isoNerve.{0} 0).inv ≫ (uliftStdIso.{0, 1} ⦋0⦌).hom) ≫ b =
        (nerveAsSmallIso.{0, 0, 1} point₀).hom ≫
          nerveMap ((AsSmall.down : AsSmall.{1} point₀ ⥤ _) ⋙ raisePoint) := by
      apply (cancel_mono (stdSimplex.isoNerve.{1} 0).inv).1
      exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    exact (show L.map (nerveMap (Join.inclRight I point₀)) ≫ raiseConeNerve I =
      ((nerveAsSmallIso.{0, 0, 1} point₀).hom ≫
        nerveMap ((AsSmall.down : AsSmall.{1} point₀ ⥤ _) ⋙ raisePoint)) ≫
          nerveMap (Join.inclRight (AsSmall.{1} I) point₁) from rfl).trans
      ((congrArg (· ≫ nerveMap (Join.inclRight (AsSmall.{1} I) point₁)) hb.symm).trans
        (Category.assoc _ _ _))
  · change simplicialRightConeDiagram.app (L.obj (nerve I)) ≫ _ = _
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc,
      OrdinaryRightCone.nerveIso_inv_base]
    rfl
  · change simplicialRightConePoint.app (L.obj (nerve I)) ≫ _ = _
    rw [← Category.assoc, ← simplicialRightConePoint.naturality]
    change (𝟙 _ ≫ simplicialRightConePoint.app _) ≫ _ = _
    rw [Category.id_comp]
    change simplicialJoinInr (nerve (AsSmall.{1} I)) (Δ[0] : SSet.{1}) ≫
      (simplicialJoinBifunctor.map (𝟙 (nerve (AsSmall.{1} I)) ×ₘ b) ≫
        (nerveJoinIso (AsSmall.{1} I) point₁).inv) = _
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
    exact congrArg (b ≫ ·) (nerveJoinIso_inr (AsSmall.{1} I) point₁)

set_option backward.isDefEq.respectTransparency false in
private theorem nerveCoconeDiagram_eval_reindex {I : Type} [SmallCategory I]
    {F : AsSmall.{1} I ⥤ AbelianGroupSmallFilteredPresentation.Ab} (c : Cocone F) (G : FGModuleRepr ℤ) :
    simplicialRightConeFunctor.map (nerveAsSmallIso.{0, 0, 1} I).hom ≫
      (nerveCoconeDiagram c ≫ discreteRestrictedYoneda ≫ evalAtVertex (generatorVertex G) spaces.{0}) =
      discreteHomNerveCocone c G := by
  rw [nerveCoconeDiagram_eval_eq, ← Category.assoc, ← raiseConeNerve_join, Category.assoc]
  change (liftedOrdinaryRightConeIso I).inv ≫ _ = (liftedOrdinaryRightConeIso I).inv ≫ _
  congr 1
  ext n x
  change discreteSpaces.app n ((typeValuedNerve (rightConeExtension c ⋙ raisedGeneratorHom G)).app n
      ((raiseConeNerve I).app n x)) = ordinaryChainSimplex (x.down ⋙ strictHomExtension c G)
  rw [discreteSpaces_app]
  apply congrArg ordinaryChainSimplex
  change x.down ⋙ ((AsSmall.up : OrdinaryRightCone I ⥤ _) ⋙ raiseCone I ⋙
    rightConeExtension c ⋙ raisedGeneratorHom G ⋙ discreteKanFunctor) = x.down ⋙ strictHomExtension c G
  rw [raiseCone_homExtension]

/-- The prescribed evaluation of the presentation is exactly the strict Hom
cocone after reindexing the base, in every simplicial degree. -/
theorem presentation_eval_reindex (A : ModuleCat.{0} ℤ) (G : FGModuleRepr ℤ) :
    simplicialRightConeFunctor.map (nerveAsSmallIso.{0, 0, 1} (Stages A)).hom ≫
      (presentation A ≫ discreteRestrictedYoneda ≫ evalAtVertex (generatorVertex G) spaces.{0}) =
      generatorHomNerveCocone A G :=
  nerveCoconeDiagram_eval_reindex (representativeCocone A) G

set_option backward.isDefEq.respectTransparency false in
private theorem exists_generatorVertex (s : (L.obj base.op) _⦋0⦌) :
    ∃ G : FG, generatorVertex G = s := by
  let x := oppositeBaseIso.hom.app (op ⦋0⦌) s
  refine ⟨(nerveEquiv x.down).unop, ?_⟩
  rw [← generatorVertex_opposite]
  have hx : ULift.up (nerveEquiv.symm (op (nerveEquiv x.down).unop)) = x :=
    ULift.ext (nerveEquiv.symm_apply_apply x.down)
  rw [hx]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app oppositeBaseIso.hom_inv_id (op ⦋0⦌)) s

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_of_generatorEvaluations {K : SSet.{1}}
    (c : simplicialRightCone K ⟶ printedPresheaves base)
    (h : ∀ G : FG, IsColimitDiagram (c ≫ evalAtVertex (generatorVertex G) spaces.{0})) :
    IsColimitDiagram c := by
  have hv (s : (L.obj base.op) _⦋0⦌) : IsColimitDiagram (c ≫ evalAtVertex s spaces.{0}) := by
    obtain ⟨G, rfl⟩ := exists_generatorVertex s
    exact h G
  exact (isColimitDiagram_functorSimplicialSet_iff c
    (fun s ↦ ⟨c ≫ evalAtVertex s spaces.{0}, (Category.assoc ..).symm, hv s⟩)).2 hv

set_option backward.isDefEq.respectTransparency false in
/-- The actual restricted Yoneda image of the represented presentation is a
colimit in presheaves of small spaces. -/
theorem presentation_discreteRestrictedYoneda_isColimitDiagram (A : ModuleCat.{0} ℤ) :
    IsColimitDiagram (presentation A ≫ discreteRestrictedYoneda) := by
  apply isColimitDiagram_of_generatorEvaluations
  intro G
  apply (isColimitDiagram_iff_of_iso (stageIso A) _).2
  change IsColimitDiagram (simplicialRightConeFunctor.map (stageIso A).hom ≫
    ((presentation A ≫ discreteRestrictedYoneda) ≫ evalAtVertex (generatorVertex G) spaces.{0}))
  rw [Category.assoc (presentation A), presentation_eval_reindex]
  exact generatorHomNerveCocone_isColimitDiagram A G

set_option backward.isDefEq.respectTransparency false in
/-- The base of the colimit cone is the restricted Yoneda diagram of the chosen
ordinary generators. -/
theorem presentation_discreteRestrictedYoneda_base (A : ModuleCat.{0} ℤ) :
    simplicialRightConeDiagram.app (nerve (Index A)) ≫
      (presentation A ≫ discreteRestrictedYoneda) =
        (nerveAsSmallIso.{0, 0, 1} (Stages A)).inv ≫
          SSet.uliftFunctor.{1, 0}.map (nerveMap (representatives A)) ≫
            (inclusionNerve ≫ discreteRestrictedYoneda) := by
  rw [← Category.assoc]
  change (simplicialJoinInl _ _ ≫ presentation A) ≫ _ = _
  rw [presentation_base_lifted]
  simp only [Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The apex is the actual restricted Yoneda presheaf of `A`. -/
theorem presentation_discreteRestrictedYoneda_apex (A : ModuleCat.{0} ℤ) :
    simplicialRightConePoint.app (nerve (Index A)) ≫
      (presentation A ≫ discreteRestrictedYoneda) =
        SSet.yonedaEquiv.symm
          (discreteRestrictedYoneda.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj A))) := by
  rw [← Category.assoc]
  change (simplicialJoinInr _ _ ≫ presentation A) ≫ _ = _
  rw [presentation_apex]
  exact SSet.yonedaEquiv_symm_comp _ _

private def discreteHomCoconeIsColimit {I : Type} [SmallCategory I] [CategoryTheory.IsFiltered I]
    {F : AsSmall.{1} I ⥤ AbelianGroupSmallFilteredPresentation.Ab} {c : Cocone F}
    (h : IsColimit c) (G : FGModuleRepr ℤ) : IsColimit (discreteHomCocone c G) := by
  let e : ModuleCat.{0} ℤ ≌ AbelianGroupSmallFilteredPresentation.Ab := AsSmall.equiv
  have hc : IsColimit (loweredCocone c) :=
    isColimitOfPreserves e.inverse (h.whiskerEquivalence (AsSmall.equiv (C := I)))
  have hY := AbelianGroupIndCompletion.restrictedYonedaMapIsColimit ℤ hc
  have hG : IsColimit ((generatorHom G).mapCocone (loweredCocone c)) :=
    isColimitOfPreserves ((evaluation _ _).obj (op ((FGModuleRepr.embed ℤ).obj G))) hY
  exact isColimitOfPreserves (SimplicialObject.const (Type 0)) hG

set_option backward.isDefEq.respectTransparency false in
/-- Restricted Yoneda into discrete spaces preserves every ordinary colimit
cocone in the ambient abelian-group category indexed by the universe raise of
a small filtered category. This is a colimit of the actual image cone. -/
theorem nerveCoconeDiagram_discreteRestrictedYoneda_isColimitDiagram
    {I : Type} [SmallCategory I] [CategoryTheory.IsFiltered I]
    {F : AsSmall.{1} I ⥤ AbelianGroupSmallFilteredPresentation.Ab} {c : Cocone F} (h : IsColimit c) :
    IsColimitDiagram (nerveCoconeDiagram c ≫ discreteRestrictedYoneda) := by
  apply isColimitDiagram_of_generatorEvaluations
  intro G
  apply (isColimitDiagram_iff_of_iso (nerveAsSmallIso.{0, 0, 1} I) _).2
  change IsColimitDiagram (simplicialRightConeFunctor.map (nerveAsSmallIso.{0, 0, 1} I).hom ≫
    ((nerveCoconeDiagram c ≫ discreteRestrictedYoneda) ≫ evalAtVertex (generatorVertex G) spaces.{0}))
  rw [Category.assoc (nerveCoconeDiagram c), nerveCoconeDiagram_eval_reindex]
  exact strictKanCocone_isColimitDiagram_of_isColimit _ _ (discreteHomCoconeIsColimit h G)

set_option backward.isDefEq.respectTransparency false in
/-- For a cocone supplied on the small category itself, raise its index and
transport the actual image cone back to the universe-lifted small nerve. -/
theorem liftedNerveCoconeDiagram_discreteRestrictedYoneda_isColimitDiagram
    {I : Type} [SmallCategory I] [CategoryTheory.IsFiltered I]
    {F : I ⥤ AbelianGroupSmallFilteredPresentation.Ab} {c : Cocone F} (h : IsColimit c) :
    IsColimitDiagram (simplicialRightConeFunctor.map (nerveAsSmallIso.{0, 0, 1} I).hom ≫
      (nerveCoconeDiagram (c.whisker (AsSmall.down : AsSmall.{1} I ⥤ I)) ≫ discreteRestrictedYoneda)) := by
  exact (isColimitDiagram_iff_of_iso (nerveAsSmallIso.{0, 0, 1} I) _).1
    (nerveCoconeDiagram_discreteRestrictedYoneda_isColimitDiagram
      (h.whiskerEquivalence (AsSmall.equiv (C := I)).symm))

end

end HigherToposTheory.AbelianGroupRestrictedYonedaColimit
