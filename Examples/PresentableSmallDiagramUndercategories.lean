module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter5.PresentableSmallDiagramUndercategories

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

noncomputable section

private abbrev I : SSet.{1} := Δ[1]
private abbrev vertex (i : Fin 2) : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

private def finiteSetChain : ULift.{1} (Fin 4) ⥤ Type where
  obj i := Fin i.down.val
  map {X Y} f := ↾Fin.castLE (show X ≤ Y from leOfHom f)
  map_id _ := rfl
  map_comp _ _ := rfl

private def finiteSetNerve : nerve (ULift.{1} (Fin 4)) ⟶ nerve (Type 0) where
  app _ := ↾fun c ↦ c ⋙ finiteSetChain
  naturality _ _ _ := rfl

/-- The joined diagram runs through finite sets of sizes zero through three. -/
private def joinedDiagram : simplicialJoin I I ⟶ spaces.{0} :=
  (simplicialJoinStdIso 1 1).hom ≫ (stdSimplex.isoNerve 3).hom ≫
    finiteSetNerve ≫ discreteSpaces

private def p : I ⟶ spaces.{0} := simplicialJoinInl I I ≫ joinedDiagram

private def q : I ⟶ simplicialUndercategory p :=
  (simplicialUndercategoryHomEquiv p I).symm ⟨joinedDiagram, rfl⟩

private theorem p_vertex (i : Fin 2) :
    p.app (op ⦋0⦌) (vertex i) = spaces.ofKan (discreteKan (Fin i.val)) := by
  rw [p, joinedDiagram, ← Category.assoc, simplicialJoinStdIso_inl]
  exact discreteSpaces_vertex (Fin i.val)

/-- The original base diagram changes from the empty space to the point. The colimit of the
joined diagram uses the original join and gives a cone in the literal undercategory. -/
example : p.app (op ⦋0⦌) (vertex 0) ≠ p.app (op ⦋0⦌) (vertex 1) ∧
    ∃ (d : simplicialRightCone (simplicialJoin I I) ⟶ spaces.{0})
      (c : simplicialRightCone I ⟶ simplicialUndercategory p),
      simplicialRightConeDiagram.app (simplicialJoin I I) ≫ d = joinedDiagram ∧
      simplicialRightConeDiagram.app I ≫ c = q ∧ IsColimitDiagram c ∧
      simplicialRightConePoint.app I ≫ c ≫ simplicialUndercategoryProjection p =
        simplicialRightConePoint.app (simplicialJoin I I) ≫ d := by
  constructor
  · rw [p_vertex, p_vertex]
    intro h
    have hKan := congrArg spaces.vertexEquiv h
    rw [spaces.vertexEquiv_ofKan, spaces.vertexEquiv_ofKan] at hKan
    have hSizes : Fin 0 = Fin 1 := congrArg (fun X : KanCat.{0} ↦ X.obj.obj (op ⦋0⦌)) hKan
    exact Fin.elim0 (cast hSizes.symm (0 : Fin 1))
  · let : FunctorToTypes.Small.{0} I := fun _ ↦ small_of_injective stdSimplex.objEquiv.injective
    have hSpaces : HasSmallColimitsIn.{0, 1} spaces.{0} := fun _ _ r ↦ exists_colimitDiagram_spaces r
    obtain ⟨d, c, hd, _, hc, hColim, _, hTip⟩ := hSpaces.exists_undercategory_colimit_of_join q
    refine ⟨d, c, ?_, hc, hColim, hTip⟩
    simpa only [q, Equiv.apply_symm_apply] using hd
