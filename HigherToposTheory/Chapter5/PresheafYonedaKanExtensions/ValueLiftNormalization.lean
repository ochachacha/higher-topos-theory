module

import all HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.EnrichedKanLabelEquivalence
import all HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.PresheafValueUniverse
import all HigherToposTheory.Chapter3.PointedSpacesClassifier

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w a b c d

namespace HigherToposTheory.PresheafValueUniverse

noncomputable section

private def normalizationOfLabels {V : Type a} [Category.{b} V] [MonoidalCategory V]
    {A : Type c} {B : Type d} [Category B] [EnrichedCategory V A] [EnrichedOrdinaryCategory V B]
    (F G : EnrichedFunctor V A B) (e : ∀ X, F.obj X ≅ G.obj X)
    (hG : ∀ X Y, G.map X Y = F.map X Y ≫ (Iso.eHomCongr V (e X) (e Y)).hom) :
    GradedNatTrans (𝟙_ (Center V)) F G where
  app X := eHomEquiv _ (e X).hom
  naturality X Y := by
    let H := X ⟶[V] Y
    let f := F.map X Y
    let g := G.map X Y
    let p := (e X).hom
    let q := (e Y).hom
    have h : f ≫ eHomWhiskerLeft V (F.obj X) q = g ≫ eHomWhiskerRight V p (G.obj Y) := by
      dsimp only [f, g, p, q]
      simp only [hG, Iso.eHomCongr_hom, Category.assoc, eHom_whisker_exchange,
        ← eHomWhiskerRight_comp_assoc, Iso.hom_inv_id, eHomWhiskerRight_id, Category.id_comp]
    simp only [Center.tensorUnit_β, Iso.trans_hom, Iso.symm_hom]
    change ((λ_ H).hom ≫ (ρ_ H).inv) ≫ (f ⊗ₘ eHomEquiv V q) ≫
        eComp V (F.obj X) (F.obj Y) (G.obj Y) =
      (eHomEquiv V p ⊗ₘ g) ≫ eComp V (F.obj X) (G.obj X) (G.obj Y)
    calc
      _ = (λ_ H).hom ≫ f ≫ eHomWhiskerLeft V (F.obj X) q := by
        simp only [eHomWhiskerLeft, Category.assoc]
        rw [tensorHom_def, Category.assoc, ← rightUnitor_inv_naturality_assoc f]
      _ = (λ_ H).hom ≫ g ≫ eHomWhiskerRight V p (G.obj Y) :=
        congrArg ((λ_ H).hom ≫ ·) h
      _ = _ := by
        simp only [eHomWhiskerRight]
        rw [← leftUnitor_naturality_assoc, Iso.hom_inv_id_assoc, tensorHom_def', Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private def normalizationTransformation :
    GradedNatTrans (𝟙_ (Center SSet.{max (u+1) w}))
      rawKanLift.{u,w} ((EnrichedFunctor.id _ smallKan.{u,w}).comp _ kanValueUniverseLift.{u,w}) :=
  normalizationOfLabels _ _ liftKanObjIso (by
    intro X Y
    change 𝟙 _ ≫ _ = _
    exact Category.id_comp _)

/-- Enlarge the actual Kan values without choosing a normalization of the one-point object. -/
def rawSpacesValueUniverseLift :
    (SSet.uliftFunctor.{max (u + 1) w + 1, u + 1}).obj spaces.{u} ⟶ spaces.{max (u + 1) w} :=
  oldNerveIso.{u,w}.hom ≫
    M.{max (u+1) w}.map
      (simplicialNerveEnrichmentULiftIso.{u, max (u + 1) w} (Old.{u,max (u+1) w})).inv ≫
      liftedSimplicialNerveMap rawKanLift

set_option backward.isDefEq.respectTransparency false in
theorem areHomotopic_spacesValueUniverseLift :
    AreHomotopic rawSpacesValueUniverseLift.{u,w} spacesValueUniverseLift.{u,w} := by
  have h := EnrichedKanLabelEquivalence.areHomotopic_enrichedKanLabels
    (𝟙 smallKan.{u,w}) rawKanLift.{u,w} kanValueUniverseLift.{u,w} normalizationTransformation
      (fun X ↦ by
        let f := (ObjectProperty.ι SSet.KanComplex).map (liftKanObjIso.{u,w} X).hom
        refine ⟨f, rfl, ?_⟩
        exact simplicialGeometricWeakEquivalences.of_isIso f)
  rw [EnrichedKanLabelEquivalence.N.map_id, EnrichedKanLabelEquivalence.U.map_id, Category.id_comp] at h
  exact h.comp_left (oldNerveIso.{u,w}.hom ≫
    M.{max (u+1) w}.map
      (simplicialNerveEnrichmentULiftIso.{u, max (u + 1) w} (Old.{u,max (u+1) w})).inv)

end

end HigherToposTheory.PresheafValueUniverse
