module

import HigherToposTheory.Chapter3.EnrichedModel.EnrichedLocalFibrations
import HigherToposTheory.Chapter1.CartesianKanMonoidalModel
import HigherToposTheory.Chapter1.SimplicialGeometricEnrichment

/-!
# A moving equivalence over the enriched walking isomorphism

The source has pairs of objects of the walking isomorphism. Its Homs come
from the first coordinates. The projection is a local fibration and the
original edge moving the first coordinate lifts along the resulting actual
model fibration.
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MorphismProperty
open HigherToposTheory HigherToposTheory.EnrichedModel HigherToposTheory.EnrichedModel.ObjectFirst
open CategoryTheory.Functor.LaxMonoidal

namespace EnrichedLocalFibrationsExamples

noncomputable section

attribute [local instance] enrichedCategory
set_option backward.isDefEq.respectTransparency false

open scoped SSet.modelCategoryQuillen

private abbrev V := SSet.{0}
local instance : ModelCategory V := kanQuillenModelCategory
local instance : MonoidalModelPushoutProduct V where
  cofibration P Q hP hQ :=
    (kanQuillen_cartesian_pushoutProduct
      (Functor.PushoutObjObj.ofHasPushout (curriedTensor V) P.hom Q.hom) hP hQ).1
  weakEquivalence_left P Q hP hQ h :=
    ((mem_trivialCofibrations_iff _).1 ((kanQuillen_cartesian_pushoutProduct
      (Functor.PushoutObjObj.ofHasPushout (curriedTensor V) P.hom Q.hom) hP hQ).2 (.inl h))).2
  weakEquivalence_right P Q hP hQ h :=
    ((mem_trivialCofibrations_iff _).1 ((kanQuillen_cartesian_pushoutProduct
      (Functor.PushoutObjObj.ofHasPushout (curriedTensor V) P.hom Q.hom) hP hQ).2 (.inr h))).2

local instance : (weakEquivalences V).IsMonoidal := by
  change simplicialGeometricWeakEquivalences.IsMonoidal
  infer_instance

private abbrev Enr := EnrichedCat.{0,1,0} V
private abbrev W := walkingIsomorphism V
private def first : W × W → W := Prod.fst
private abbrev C := onLabels first
private abbrev F : C ⟶ W := reindexComparison first
private abbrev x₀ : C := (WalkingIsomorphismObject.source, WalkingIsomorphismObject.target)
private abbrev y₀ : W := WalkingIsomorphismObject.target

private theorem allCofibrant (X : V) : IsCofibrant X := by
  rw [isCofibrant_iff, SSet.modelCategoryQuillen.cofibration_iff]
  infer_instance

private theorem targetLocallyFibrant : IsLocallyFibrant (V := V) W := fun _ _ ↦
  (isFibrant_iff_of_isTerminal (𝟙 (𝟙_ V)) CartesianMonoidalCategory.isTerminalTensorUnit).2
    inferInstance

private theorem projectionIsLocalFibration : IsLocalFibration F := by
  let : IsCofibrant (𝟙_ V) := allCofibrant _
  have hF : HasHomFibrations F := fun _ _ ↦ inferInstanceAs (Fibration (𝟙 (𝟙_ V)))
  refine ⟨hF, (strongHomotopyIsofibration_iff_equivalenceLifting allCofibrant F hF targetLocallyFibrant).2 ?_⟩
  intro x y f hf
  let y' : C := (y, x.2)
  let g : 𝟙_ V ⟶ (x ⟶[V] y') := f
  let G := forgetHo F
  let Q := homotopyBase V
  let fullFaithful := underlyingFullyFaithful (transport Q F) fun _ _ ↦ by
    change IsIso (Q.map (𝟙 (𝟙_ V)))
    infer_instance
  let : G.Full := fullFaithful.full
  let : G.Faithful := fullFaithful.faithful
  have hm : G.map (strongHomotopyArrow g) = strongHomotopyArrow f := by
    change (ε Q ≫ Q.map f) ≫ Q.map (𝟙 (𝟙_ V)) = ε Q ≫ Q.map f
    exact (congrArg ((ε Q ≫ Q.map f) ≫ ·) (Q.map_id (𝟙_ V))).trans (Category.comp_id _)
  let : IsIso (G.map (strongHomotopyArrow g)) := hm.symm ▸ hf
  refine ⟨y', rfl, g, isIso_of_reflects_iso _ G, ?_⟩
  rw [FilteredEnrichedColimits.mapHom_rfl]
  exact Category.comp_id _

private def targetEdge : 𝟙_ V ⟶ (F.obj x₀ ⟶[V] y₀) := 𝟙 _

private theorem targetEdge_isEquivalence : IsStrongEnrichedEquivalence targetEdge :=
  isIso_localizedClassifiedEdge_walkingArrowToIsomorphism

example (M : ModelCategory Enr) (hLP : IsLocallyPresentable.{0} Enr)
    {I J : Type} {S T : I → V} {K L : J → V}
    {g : ∀ t, S t ⟶ T t} (j : ∀ t, K t ⟶ L t) (hJ : (ofHoms j).rlp = fibrations V)
    (hV : weakSaturation.{0} (ofHoms g) = cofibrations V)
    (hE : letI := M; cofibrations Enr = weakSaturation.{0} (mixedGenerators g))
    (hW : letI := M; weakEquivalences Enr = enrichedWeakEquivalences V)
    (hProper : letI := M; IsLeftProper Enr) (hInv : letI := M; EnrichedInvertibility (V := V)) :
    letI := M
    IsFibrant W ∧ Fibration F ∧ IsLocalFibration F ∧
      ∃ (y' : C) (h : F.obj y' = y₀) (f' : 𝟙_ V ⟶ (x₀ ⟶[V] y')),
        x₀ ≠ y' ∧ IsStrongEnrichedEquivalence f' ∧
          f' ≫ FilteredEnrichedColimits.mapHom F rfl h = targetEdge := by
  let := M
  let := hLP
  let : IsFibrant W := (isFibrant_iff_isLocallyFibrant j hJ hV hE hW hProper hInv allCofibrant W).2
    targetLocallyFibrant
  let : Fibration F := (fibration_iff_isLocalFibration j hJ hV hE hW hProper hInv allCofibrant F).2
    projectionIsLocalFibration
  have hL := (fibration_iff_isLocalFibration j hJ hV hE hW hProper hInv allCofibrant F).1 inferInstance
  obtain ⟨y', h, f', hf', hMap⟩ := lifts_enrichedEquivalence_of_fibration hV hE hW hProper hInv
    allCofibrant F x₀ y₀ targetEdge targetEdge_isEquivalence
  refine ⟨inferInstance, inferInstance, hL, y', h, f', ?_, hf', hMap⟩
  intro e
  have hDistinct : WalkingIsomorphismObject.source = WalkingIsomorphismObject.target :=
    (congrArg F.obj e).trans h
  cases hDistinct

end

end EnrichedLocalFibrationsExamples
