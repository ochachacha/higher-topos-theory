module

import all HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.EnrichedKanLabelEquivalence

import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import all HigherToposTheory.Chapter5.PresheafRestrictionAdjunction
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.PresheafYonedaChange
import HigherToposTheory.Chapter2.HomotopicMorphisms

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.EnrichedHomDiagrams

noncomputable section

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

private abbrev U := SSet.uliftFunctor.{u + 1, u}
private abbrev N := simplicialNerveFunctor.{u}
private abbrev O := NativeCoherentOpposite.O
private abbrev P (C : SmallSimplicialCategory.{u}) := SimplicialCategoryProduct.obj (O C) C

private abbrev pairMap {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D) : P C ⟶ P D :=
  SimplicialCategoryProduct.map (NativeCoherentOpposite.opHom F) F

private abbrev homLabel (C : SmallSimplicialCategory.{u})
    (hC : ∀ a b : C, (a ⟶[SSet.{u}] b).KanComplex) :=
  coherentTwoVariableHom C hC

private abbrev homMap {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D) (a : P C) :=
  F.map a.1.unop a.2

set_option backward.isDefEq.respectTransparency false in
private theorem enrichedMap_comp_simplex {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D)
    {a b c : C} (d : SimplexCategoryᵒᵖ)
    (h : (a ⟶[SSet.{u}] b).obj d) (k : (b ⟶[SSet.{u}] c).obj d) :
    ((F).map a c).app d (cmp h k) =
      cmp (((F).map a b).app d h) (((F).map b c).app d k) :=
  congrArg (fun t : ((a ⟶[SSet.{u}] b) ⊗ (b ⟶[SSet.{u}] c)) ⟶
      ((F).obj a ⟶[SSet.{u}] (F).obj c) ↦
        t.app d (h, k)) ((F).map_comp a b c)

set_option backward.isDefEq.respectTransparency false in
private def homMapTransformation {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D)
    (hC : ∀ a b : C, (a ⟶[SSet.{u}] b).KanComplex)
    (hD : ∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex) :
    GradedNatTrans (𝟙_ (Center SSet.{u})) (homLabel C hC)
      ((pairMap F).comp SSet.{u} (homLabel D hD)) where
  app a := MonoidalClosed.curry' (homMap F a)
  naturality a b := by
    rw [RelativeNerve.kanComposition, RelativeNerve.kanComposition]
    apply uncurry_injective
    simp only [uncurry_natural_left]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨h, ⟨⟨⟩, r, s⟩⟩
    let X := homValue (C) a
    let Y := homValue (C) b
    let X' := homValue (D) ((pairMap F).obj a)
    let Y' := homValue (D) ((pairMap F).obj b)
    let m : X ⟶ X' := homMap F a
    let n : Y ⟶ Y' := homMap F b
    let Ha := MonoidalClosed.curry (homAction a b)
    let Hb := MonoidalClosed.curry (homAction ((pairMap F).obj a) ((pairMap F).obj b))
    change ((ihom.ev Y).app Y').app d
        ⟨((ihom.ev X).app Y).app d ⟨h, Ha.app d (r, s)⟩, (MonoidalClosed.curry' n).app d PUnit.unit⟩ =
      ((ihom.ev X').app Y').app d
        ⟨((ihom.ev X).app X').app d ⟨h, (MonoidalClosed.curry' m).app d PUnit.unit⟩,
          Hb.app d (((F.map b.1.unop a.1.unop).app d r), ((F.map a.2 b.2).app d s))⟩
    simp only [MonoidalClosed.curry', eval_curry, Ha, Hb, NatTrans.comp_app, ConcreteCategory.comp_apply]
    change n.app d (((ihom.ev X).app Y).app d ⟨h, Ha.app d (r, s)⟩) =
      ((ihom.ev X').app Y').app d
        ⟨m.app d h, Hb.app d ((F.map b.1.unop a.1.unop).app d r, (F.map a.2 b.2).app d s)⟩
    dsimp only [Ha, Hb]
    rw [eval_curry, eval_curry]
    change (F.map b.1.unop b.2).app d (cmp r (cmp h s)) =
      cmp ((F.map b.1.unop a.1.unop).app d r)
        (cmp ((F.map a.1.unop a.2).app d h) ((F.map a.2 b.2).app d s))
    rw [enrichedMap_comp_simplex, enrichedMap_comp_simplex]



set_option backward.isDefEq.respectTransparency false in
/-- The comparison of actual Hom diagrams is a coherent equivalence when the
given enriched Hom maps are weak homotopy equivalences. -/
theorem areHomotopic_enrichedHomDiagram {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D)
    (hC : ∀ a b : C, (a ⟶[SSet.{u}] b).KanComplex)
    (hD : ∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex)
    (hF : ∀ a b : C, simplicialGeometricWeakEquivalences (F.map a b)) :
    AreHomotopic (liftedSimplicialNerveMap (homLabel C hC))
      (U.map (N.map (pairMap F)) ≫ liftedSimplicialNerveMap (homLabel D hD)) :=
  EnrichedKanLabelEquivalence.areHomotopic_enrichedKanLabels (pairMap F)
    (homLabel C hC) (homLabel D hD) (homMapTransformation F hC hD)
    (fun a ↦ ⟨homMap F a, rfl, hF a.1.unop a.2⟩)

private def nervePair {A : SSet.{u}} {C : SmallSimplicialCategory.{u}}
    (g : A ⟶ N.obj C) : A.op ⊗ A ⟶ N.obj (P C) :=
  ((opFunctor.map g ≫ (reversedNerveIso C).hom) ⊗ₘ g) ≫
    (coherentNerveProductIso (O C) C).hom

set_option backward.isDefEq.respectTransparency false in
private theorem nervePair_simplex {A : SSet.{u}} {C : SmallSimplicialCategory.{u}}
    (g : A ⟶ N.obj C) (d : SimplexCategoryᵒᵖ) (s : (A.op ⊗ A).obj d) :
    (nervePair g).app d s = SimplicialCategoryProduct.pair
      ((opFunctor.map g ≫ (reversedNerveIso C).hom).app d s.1) (g.app d s.2) := by
  apply BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit _ _)
  · change _ ≫ SimplicialCategoryProduct.π₁ _ _ = _ ≫ SimplicialCategoryProduct.π₁ _ _
    rw [SimplicialCategoryProduct.pair_π₁]
    have h : nervePair g ≫ N.map (SimplicialCategoryProduct.π₁ (O C) C) =
        fst A.op A ≫ (opFunctor.map g ≫ (reversedNerveIso C).hom) := by
      rw [nervePair, Category.assoc, coherentNerveProductIso_π₁,
        CartesianMonoidalCategory.tensorHom_fst]
    exact congrArg (fun f : A.op ⊗ A ⟶ N.obj (O C) ↦ f.app d s) h
  · change _ ≫ SimplicialCategoryProduct.π₂ _ _ = _ ≫ SimplicialCategoryProduct.π₂ _ _
    rw [SimplicialCategoryProduct.pair_π₂]
    have h : nervePair g ≫ N.map (SimplicialCategoryProduct.π₂ (O C) C) =
        snd A.op A ≫ g := by
      rw [nervePair, Category.assoc, coherentNerveProductIso_π₂,
        CartesianMonoidalCategory.tensorHom_snd]
    exact congrArg (fun f : A.op ⊗ A ⟶ N.obj C ↦ f.app d s) h

set_option backward.isDefEq.respectTransparency false in
private theorem nervePair_naturality {A : SSet.{u}} {C D : SmallSimplicialCategory.{u}}
    (g : A ⟶ N.obj C) (F : C ⟶ D) :
    nervePair g ≫ N.map (pairMap F) = nervePair (g ≫ N.map F) := by
  have h : (opFunctor.map g ≫ (reversedNerveIso C).hom) ≫
      N.map (NativeCoherentOpposite.opHom F) =
        opFunctor.map (g ≫ N.map F) ≫ (reversedNerveIso D).hom := by
    rw [Category.assoc, ← reverseNerve_naturality, ← Functor.map_comp_assoc]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  change (nervePair g).app d s ≫ pairMap F = (nervePair (g ≫ N.map F)).app d s
  rw [nervePair_simplex, nervePair_simplex]
  apply BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit _ _)
  · change _ ≫ SimplicialCategoryProduct.π₁ _ _ = _ ≫ SimplicialCategoryProduct.π₁ _ _
    simp only [pairMap, SimplicialCategoryProduct.map, Category.assoc,
      SimplicialCategoryProduct.pair_π₁, SimplicialCategoryProduct.pair_π₁_assoc]
    exact congrArg (fun k : A.op ⟶ N.obj (O D) ↦ k.app d s.1) h
  · change _ ≫ SimplicialCategoryProduct.π₂ _ _ = _ ≫ SimplicialCategoryProduct.π₂ _ _
    simp only [pairMap, SimplicialCategoryProduct.map, Category.assoc,
      SimplicialCategoryProduct.pair_π₂, SimplicialCategoryProduct.pair_π₂_assoc]
    rfl

/-- The two-variable Hom diagram with its literal ordered source projections. -/
def joint {A : SSet.{u}} {C : SmallSimplicialCategory.{u}} (g : A ⟶ N.obj C)
    (hC : ∀ a b : C, (a ⟶[SSet.{u}] b).KanComplex) :
    U.obj A.op ⊗ U.obj A ⟶ spaces.{u} :=
  Functor.LaxMonoidal.μ U A.op A ≫ U.map (nervePair g) ≫ liftedSimplicialNerveMap (homLabel C hC)

set_option backward.isDefEq.respectTransparency false in
theorem joint_topologicalCoherentRealizationAdjunction_unit (A : SSet.{u}) :
    joint (topologicalCoherentRealizationAdjunction.unit.app A) (rsKan A) =
      uncurry (printedYonedaEmbedding A) := by
  rw [printedYonedaEmbedding, uncurry_curry, joint, ← presheaves.printedYonedaMap_originalPair]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem areHomotopic_joint {A : SSet.{u}} {C D : SmallSimplicialCategory.{u}}
    (g : A ⟶ N.obj C) (F : C ⟶ D)
    (hC : ∀ a b : C, (a ⟶[SSet.{u}] b).KanComplex)
    (hD : ∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex)
    (hF : ∀ a b : C, simplicialGeometricWeakEquivalences (F.map a b)) :
    AreHomotopic (joint g hC) (joint (g ≫ N.map F) hD) := by
  have h := (areHomotopic_enrichedHomDiagram F hC hD hF).comp_left
    (Functor.LaxMonoidal.μ U A.op A ≫ U.map (nervePair g))
  simpa only [joint, Category.assoc, ← U.map_comp_assoc, nervePair_naturality] using h


end

end HigherToposTheory.EnrichedHomDiagrams
