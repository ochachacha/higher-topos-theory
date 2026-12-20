module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter5.PresentableDiagramOvercategories

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory
open scoped Simplicial

noncomputable section

private abbrev I : SSet.{1} := Δ[1]
private abbrev vertex (i : Fin 2) : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

private def finiteChain : ULift.{1} (Fin 4) ⥤ Type where
  obj n := Fin n.down.val
  map f := ↾Fin.castLE (leOfHom f : _)
  map_id _ := rfl
  map_comp _ _ := rfl

private def finiteChainNerve : nerve (ULift.{1} (Fin 4)) ⟶ nerve (Type 0) where
  app _ := ↾fun c ↦ c ⋙ finiteChain
  naturality _ _ _ := rfl

private def joined : simplicialJoin I I ⟶ spaces.{0} :=
  (simplicialJoinStdIso 1 1).hom ≫ (stdSimplex.isoNerve 3).hom ≫ finiteChainNerve ≫ discreteSpaces

private def p : I ⟶ spaces.{0} := simplicialJoinInr I I ≫ joined

private def diagram : I ⟶ simplicialOvercategory p :=
  (simplicialOvercategoryHomEquiv p I).symm ⟨joined, rfl⟩

private theorem projection :
    diagram ≫ simplicialOvercategoryProjection p = simplicialJoinInl I I ≫ joined := by
  rw [simplicialOvercategoryProjection_homEquiv, diagram, Equiv.apply_symm_apply]

private theorem fixedVertex (i : Fin 2) : p.app (op ⦋0⦌) (vertex i) =
    spaces.ofKan (discreteKan (Fin (i.val + 2))) := by
  rw [p, joined, ← Category.assoc, simplicialJoinStdIso_inr]
  change discreteSpaces.app (op ⦋0⦌) (nerveEquiv.symm (Fin (2 + i.val))) = _
  rw [discreteSpaces_vertex, Nat.add_comm]

private theorem projectedVertex (i : Fin 2) :
    (diagram ≫ simplicialOvercategoryProjection p).app (op ⦋0⦌) (vertex i) =
      spaces.ofKan (discreteKan (Fin i.val)) := by
  rw [projection, joined, ← Category.assoc, simplicialJoinStdIso_inl]
  exact discreteSpaces_vertex (Fin i.val)

private theorem discreteFiniteSpace_injective :
    Function.Injective (fun n : ℕ ↦ spaces.ofKan (discreteKan (Fin n))) := by
  intro a b h
  have hKan := congrArg spaces.vertexEquiv h
  rw [spaces.vertexEquiv_ofKan, spaces.vertexEquiv_ofKan] at hKan
  have hFin : Fin a = Fin b := congrArg (fun X : KanCat.{0} ↦ X.obj.obj (op ⦋0⦌)) hKan
  simpa only [Fintype.card_fin] using Fintype.card_congr (Equiv.cast hFin)

/-- The original fixed diagram is the inclusion of a two-element set into a three-element set.
The ordinary slice diagram varies from the empty set to a singleton, with the original family
of inclusions. Its colimit cone has colimit projections to both the ambient and fat slice. -/
example : p.app (op ⦋0⦌) (vertex 0) ≠ p.app (op ⦋0⦌) (vertex 1) ∧
    ∃ c : simplicialRightCone I ⟶ simplicialOvercategory p,
      simplicialRightConeDiagram.app I ≫ c = diagram ∧ IsColimitDiagram c ∧
      IsColimitDiagram (c ≫ simplicialOvercategoryProjection p) ∧
      IsColimitDiagram (c ≫ fatOvercategoryComparison p) ∧
      ((simplicialRightConeDiagram.app I ≫ c) ≫ simplicialOvercategoryProjection p).app
        (op ⦋0⦌) (vertex 0) ≠
        ((simplicialRightConeDiagram.app I ≫ c) ≫ simplicialOvercategoryProjection p).app
          (op ⦋0⦌) (vertex 1) := by
  let : FunctorToTypes.Small.{0} I := fun _ ↦ small_of_injective stdSimplex.objEquiv.injective
  have hSpaces : HasSmallColimitsIn.{0, 1} spaces.{0} := fun _ _ q ↦ exists_colimitDiagram_spaces q
  obtain ⟨c, hc, hColim, hProjection⟩ := exists_smallColimitDiagram_overcategory hSpaces p diagram
  refine ⟨?_, c, hc, hColim, hProjection, (smallColimitDiagram_overcategory_comparison p c).1.1 hColim, ?_⟩
  · rw [fixedVertex, fixedVertex]
    exact fun h ↦ (by decide : (2 : ℕ) ≠ 3) (discreteFiniteSpace_injective h)
  · rw [hc, projectedVertex, projectedVertex]
    exact fun h ↦ (by decide : (0 : ℕ) ≠ 1) (discreteFiniteSpace_injective h)

/-- The cylinder of the original nonconstant family restricts to the corrected endpoint pair.
The first component of that pair is the constant diagram at the original varying apex. -/
example :
    (diagram ≫ fatOvercategoryComparison p ≫ fatOvercategoryCylinder p) ≫
      (pre (smallOvercategoryEndpointInclusion I)).app spaces.{0} =
      (diagram ≫ simplicialOvercategoryProjection p) ≫ smallOvercategoryEndpointValues p ∧
      smallOvercategoryEndpointValues p ≫ (pre Limits.coprod.inl).app spaces.{0} =
        curry (snd I spaces.{0}) ∧
      smallOvercategoryEndpointValues p ≫ (pre Limits.coprod.inr).app spaces.{0} =
        curry (fst I spaces.{0} ≫ p) := by
  refine ⟨?_, smallOvercategoryEndpointValues_inl p, smallOvercategoryEndpointValues_inr p⟩
  rw [Category.assoc, Category.assoc, (isPullback_smallOvercategoryEndpoints p).w,
    fatOvercategoryComparison_projection_assoc, Category.assoc]

/-- For this nonconstant diagram, the native presentability conclusion concerns the same
ordinary overcategory and leaves its colimit cone over the original diagram. -/
example (hSpaces : IsPresentableQuasicategory.{0, 1} spaces.{0}) :
    IsPresentableQuasicategory.{0, 1} (simplicialOvercategory p) ∧
    ∃ c : simplicialRightCone I ⟶ simplicialOvercategory p,
      simplicialRightConeDiagram.app I ≫ c = diagram ∧
      IsColimitDiagram (c ≫ simplicialOvercategoryProjection p) := by
  let : FunctorToTypes.Small.{0} I := fun _ ↦ small_of_injective stdSimplex.objEquiv.injective
  let : spaces.{0}.Quasicategory := hSpaces.1
  obtain ⟨c, hc, _, hProjection⟩ :=
    exists_smallColimitDiagram_overcategory hSpaces.2.2 p diagram
  exact ⟨isPresentableQuasicategory_overcategory p hSpaces, c, hc, hProjection⟩
