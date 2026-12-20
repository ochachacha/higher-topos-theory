module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter5.PresentableFunctorQuasicategories
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open scoped Simplicial

noncomputable section

private abbrev I : SSet.{1} := Δ[1]
private abbrev vertex (i : Fin 2) : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

/-- The square of finite sets has sizes zero, one, one and two, with all maps inclusions. -/
private def squareSets : ULift.{1} (Fin 2 × Fin 2) ⥤ Type where
  obj v := Fin (v.down.1.val + v.down.2.val)
  map f := ↾Fin.castLE (Nat.add_le_add (leOfHom f).1 (leOfHom f).2)
  map_id _ := rfl
  map_comp _ _ := rfl

private def squareNerve : nerve (ULift.{1} (Fin 2 × Fin 2)) ⟶ nerve (Type 0) where
  app _ := ↾fun c ↦ c ⋙ squareSets
  naturality _ _ _ := rfl

private def square : I ⊗ I ⟶ spaces.{0} :=
  (prodStdSimplex.isoNerve 1 1).hom ≫ squareNerve ≫ discreteSpaces

private def diagram : I ⟶ (ihom I).obj spaces.{0} := curry square

private theorem diagram_corner (i j : Fin 2) :
    (diagram ≫ evalAtVertex (vertex i) spaces.{0}).app (op ⦋0⦌) (vertex j) =
      spaces.ofKan (discreteKan (Fin (i.val + j.val))) := by
  rw [comp_evalAtVertex, diagram, uncurry_curry]
  change square.app (op ⦋0⦌) (vertex i, vertex j) = _
  rw [square]
  exact discreteSpaces_vertex (Fin (i.val + j.val))

private theorem empty_ne_singleton :
    spaces.ofKan (discreteKan (Fin 0)) ≠ spaces.ofKan (discreteKan (Fin 1)) := by
  intro h
  have hKan := congrArg spaces.vertexEquiv h
  rw [spaces.vertexEquiv_ofKan, spaces.vertexEquiv_ofKan] at hKan
  have hSizes : Fin 0 = Fin 1 := congrArg (fun X : KanCat.{0} ↦ X.obj.obj (op ⦋0⦌)) hKan
  exact Fin.elim0 (cast hSizes.symm (0 : Fin 1))

/-- Both the parameter and the diagram vary. The resulting actual cone restricts to the
original square and its evaluations at both parameter vertices are colimit cones. -/
example : ∃ c : simplicialRightCone I ⟶ (ihom I).obj spaces.{0},
    simplicialRightConeDiagram.app I ≫ c = diagram ∧ IsColimitDiagram c ∧
    (∀ s : I _⦋0⦌, IsColimitDiagram (c ≫ evalAtVertex s spaces.{0})) ∧
    ((simplicialRightConeDiagram.app I ≫ c) ≫ evalAtVertex (vertex 0) spaces.{0}).app
      (op ⦋0⦌) (vertex 0) ≠
      ((simplicialRightConeDiagram.app I ≫ c) ≫ evalAtVertex (vertex 0) spaces.{0}).app
        (op ⦋0⦌) (vertex 1) ∧
    ((simplicialRightConeDiagram.app I ≫ c) ≫ evalAtVertex (vertex 0) spaces.{0}).app
      (op ⦋0⦌) (vertex 0) ≠
      ((simplicialRightConeDiagram.app I ≫ c) ≫ evalAtVertex (vertex 1) spaces.{0}).app
        (op ⦋0⦌) (vertex 0) := by
  let : FunctorToTypes.Small.{0} I := fun _ ↦ small_of_injective stdSimplex.objEquiv.injective
  have hSpaces : HasSmallColimitsIn.{0, 1} spaces.{0} := fun _ _ q ↦ exists_colimitDiagram_spaces q
  obtain ⟨c, hc, hColim, hEvaluation⟩ := hSpaces.exists_colimitDiagram_functor diagram
  refine ⟨c, hc, hColim, hEvaluation, ?_, ?_⟩
  · rw [hc, diagram_corner, diagram_corner]
    exact empty_ne_singleton
  · rw [hc, diagram_corner, diagram_corner]
    exact empty_ne_singleton
