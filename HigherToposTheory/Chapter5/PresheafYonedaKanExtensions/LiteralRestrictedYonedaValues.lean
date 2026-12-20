module

public import HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.PresheafYonedaSelfKan
import all HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.PresheafYonedaSelfKan
import all HigherToposTheory.Chapter5.PresheafRestrictionAdjunction
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.Presheaves
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories
import HigherToposTheory.Chapter2.RightMappingQuillenEquivalence
import HigherToposTheory.Chapter4.CoherentNerveUnitEquivalence
import HigherToposTheory.Chapter1.GeometricKanComparison

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open EnrichedCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- Each literal presheaf vertex in restricted Yoneda is the original
representable evaluated by precomposition with the original map. -/
theorem largeRestrictedYoneda_vertex {C D : SSet.{u}} (f : C ⟶ D) (d : D _⦋0⦌) :
    (functionSpaceVertexEquiv _ _).symm ((largeRestrictedYoneda f).app (op ⦋0⦌) (ULift.up d)) =
      presheaves.oppositeLift f ≫ printedYonedaPresheaf d := by
  apply (functionSpaceVertexEquiv _ _).injective
  rw [Equiv.apply_symm_apply]
  change ((pre (presheaves.oppositeLift f)).app spaces.{u}).app (op ⦋0⦌)
    (printedYonedaVertex d) = _
  rw [printedYonedaPresheaf_asVertex, functionSpaceVertexEquiv_pre]

/-- Evaluation of the literal restricted representable retains both
original vertices of the actual realization–singular Hom. -/
theorem largeRestrictedYoneda_value {C D : SSet.{u}} (f : C ⟶ D) (c : C _⦋0⦌) (d : D _⦋0⦌) :
    (spaces.vertexEquiv
      (((functionSpaceVertexEquiv _ _).symm ((largeRestrictedYoneda f).app (op ⦋0⦌) (ULift.up d))).app
        (op ⦋0⦌) (printedYonedaEvaluationVertex c))).obj =
      (printedYonedaObject (f.app (op ⦋0⦌) c) ⟶[SSet.{u}] printedYonedaObject d) := by
  rw [largeRestrictedYoneda_vertex]
  change (spaces.vertexEquiv ((printedYonedaPresheaf d).app (op ⦋0⦌)
    (printedYonedaEvaluationVertex (f.app (op ⦋0⦌) c)))).obj = _
  exact printedYonedaPresheaf_vertex d _

private theorem exists_geometric_from_rightMappingSingular (X : SSet.{u}) [X.KanComplex] :
    ∃ f : (rightMappingSingular coherentRealizationObjectsIso).obj X ⟶ X,
      simplicialGeometricWeakEquivalences f := by
  let a := coherentRightMappingAdjunction
  let f := (a.homEquiv X X) (coherentRightMappingProjection.app X)
  let : ((rightMappingSingular coherentRealizationObjectsIso).obj X).KanComplex :=
    kanComplex_rightMappingSingular_obj X
  have hf : rightMappingRealization.map f ≫ a.counit.app X = coherentRightMappingProjection.app X := by
    exact (a.homEquiv_counit X X f).symm.trans (Equiv.symm_apply_apply _ _)
  have h₀ := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
    (coherentRightMappingProjection_geometricWeakEquivalence X)
  let : IsIso (toKanHomotopyCategory.map (a.counit.app X)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (coherentRightMappingCounit_geometricWeakEquivalence X)
  have : IsIso (toKanHomotopyCategory.map (rightMappingRealization.map f) ≫
      toKanHomotopyCategory.map (a.counit.app X)) := by rwa [← Functor.map_comp, hf]
  have h₁ : simplicialGeometricWeakEquivalences f :=
    (geometricWeakEquivalence_rightMappingRealization_map_iff f).1
      (simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _
        (IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map (a.counit.app X))))
  obtain ⟨g, h₂, h₃⟩ := (isIso_toKanHomotopyCategory_map_iff_of_kan f).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 h₁)
  exact ⟨g, simplicialGeometricWeakEquivalences_of_homotopyInverse ⟨f, h₃, h₂⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- The value of the actual representable at an original pair has a small
model whenever the original right mapping space does. -/
theorem essentiallySmall_printedYonedaHom {D : SSet.{u}} [D.Quasicategory]
    (x y : D _⦋0⦌)
    (h : IsEssentiallySmallSpace.{v} (HigherToposTheory.rightMappingSpace x y)) :
    IsEssentiallySmallSpace.{v} (printedYonedaObject x ⟶[SSet.{u}] printedYonedaObject y) := by
  let C := realizationSingularCategory D
  let N := simplicialNerveFunctor.obj C
  let e : D ⟶ N := topologicalCoherentRealizationAdjunction.unit.app D
  let : N.Quasicategory := topologicalNerve_quasicategory _
  let a : N _⦋0⦌ := e.app (op ⦋0⦌) x
  let b : N _⦋0⦌ := e.app (op ⦋0⦌) y
  let H := (coherentNerveVertexEquiv C a ⟶[SSet.{u}] coherentNerveVertexEquiv C b)
  have hx : coherentNerveVertexEquiv C a = printedYonedaObject x := printedYonedaObject_unit x
  have hy : coherentNerveVertexEquiv C b = printedYonedaObject y := printedYonedaObject_unit y
  let : H.KanComplex := by
    dsimp only [H]
    rw [hx, hy]
    exact rsKan D _ _
  obtain ⟨z, hz⟩ := exists_geometric_from_rightMappingSingular H
  have hz' : simplicialGeometricWeakEquivalences ((coherentNerveRightMappingIso a b).hom ≫ z) :=
    simplicialGeometricWeakEquivalences.comp_mem _ _ (simplicialGeometricWeakEquivalences.of_isIso _) hz
  have he : categoricalEquivalences e :=
    (topologicalCoherentRealizationUnit_isCategoricalEquivalence D).categoricalEquivalences
  have hm : simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap e x y) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      ((rightMappingInverse_iff_shared e x y).2
        (((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse (X := D) (Y := N) e).1 he).2 x y))
  obtain ⟨K, hK, hKK, g, hg⟩ := h
  have hH : IsEssentiallySmallSpace.{v} H := ⟨K, hK, hKK, (g ≫ HigherToposTheory.rightMappingSpaceMap e x y) ≫ ((coherentNerveRightMappingIso a b).hom ≫ z),
    simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.comp_mem _ _ hg hm) hz'⟩
  simpa only [H, hx, hy] using hH

/-- Local smallness applies to the evaluated literal composite, at the original
smallness bound, for an arbitrary common ambient of the target. -/
theorem largeRestrictedYoneda_value_essentiallySmall {C D : SSet.{u}} [D.Quasicategory]
    (f : C ⟶ D) (c : C _⦋0⦌) (d : D _⦋0⦌)
    (hD : ∀ x y : D _⦋0⦌, IsEssentiallySmallSpace.{v} (HigherToposTheory.rightMappingSpace x y)) :
    IsEssentiallySmallSpace.{v} (spaces.vertexEquiv
      (((functionSpaceVertexEquiv _ _).symm ((largeRestrictedYoneda f).app (op ⦋0⦌) (ULift.up d))).app
        (op ⦋0⦌) (printedYonedaEvaluationVertex c))).obj := by
  rw [largeRestrictedYoneda_value]
  exact essentiallySmall_printedYonedaHom _ _ (hD _ _)

end

end HigherToposTheory
