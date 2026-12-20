module

public import HigherToposTheory.Chapter5.PrintedYoneda
public import HigherToposTheory.Chapter3.CartesianExponentials
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter3.PointedSpacesClassifier

/-!
# Evaluation of the Yoneda map

The functor of [HTT §5.1.3, printed p. 320](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=338)
is obtained by currying the two-variable realization–singular Hom. Its evaluation
at an original vertex in the contravariant variable is the nerve of the enriched
Hom from the corresponding realization–singular object, with its original
postcomposition action.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev O := NativeCoherentOpposite.O
private abbrev N := simplicialNerveFunctor.{u}

private abbrev spaceUnit (A : SSet.{u}) : A ⟶ N.obj (realizationSingularCategory A) :=
  topologicalCoherentRealizationAdjunction.unit.app A

/-- The actual curried Yoneda simplicial map of HTT §5.1.3. -/
def printedYonedaEmbedding (A : SSet.{u}) :
    SSet.uliftFunctor.{u + 1, u}.obj A ⟶ (ihom (SSet.uliftFunctor.{u + 1, u}.obj A.op)).obj spaces.{u} :=
  curry (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} A.op A ≫ printedYonedaMap A)

/-- The original vertex, lifted into the opposite indexing shape of presheaves. -/
abbrev printedYonedaEvaluationVertex {A : SSet.{u}} (x : A _⦋0⦌) :
    (SSet.uliftFunctor.{u + 1, u}.obj A.op) _⦋0⦌ :=
  ULift.up (opObjEquiv.symm x)

/-- The realization–singular object of an original vertex. -/
abbrev printedYonedaObject {A : SSet.{u}} (x : A _⦋0⦌) : realizationSingularCategory A :=
  LeanFormalizations.Quasicategories.RightMappingComparison.vertex
    coherentRealization coherentRealizationObjectsIso x

set_option backward.isDefEq.respectTransparency false in
/-- The topological realization–singular unit sends an original vertex to its
original object under the coherent nerve's vertex identification. -/
theorem printedYonedaObject_unit {A : SSet.{u}} (x : A _⦋0⦌) :
    coherentNerveVertexEquiv (realizationSingularCategory A)
      ((topologicalCoherentRealizationAdjunction.unit.app A).app (op ⦋0⦌) x) =
      printedYonedaObject x := by
  let t := topologicalCoherentRealization.obj A
  let v := (topUnit A).app (op ⦋0⦌) x
  have h : topologicalNerveVertexEquiv t v =
      LeanFormalizations.Quasicategories.RightMappingComparison.vertex
        coherentRealization coherentRealizationObjectsIso x := by
    rw [← topologicalCoherentRealizationCounit_obj, ←
      LeanFormalizations.Quasicategories.RightMappingComparison.vertex_map coherentRealization
        coherentRealizationObjectsIso (topUnit A)]
    exact congrArg (fun g : t ⟶ t ↦ g.obj (printedYonedaObject x))
      (topologicalCoherentRealizationAdjunction.left_triangle_components A)
  exact h

/-- The enriched Hom out of the original vertex, acting on its target variable. -/
def printedYonedaEvaluationLabel {A : SSet.{u}} (x : A _⦋0⦌) :
    EnrichedFunctor SSet.{u} (realizationSingularCategory A) KanCat.{u} :=
  (SimplicialCategoryProduct.pair
      (constantLabel (realizationSingularCategory A) (O (realizationSingularCategory A))
        (op (printedYonedaObject x))) (𝟙 (realizationSingularCategory A))).comp SSet.{u}
    (coherentTwoVariableHom (realizationSingularCategory A) (rsKan A))

private theorem liftedProduct_apply {X Y : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    (a : (SSet.uliftFunctor.{u + 1, u}.obj X).obj d) (b : (SSet.uliftFunctor.{u + 1, u}.obj Y).obj d) :
    (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} X Y).app d ⟨a, b⟩ = ULift.up (a.down, b.down) := by
  apply ULift.ext
  apply Prod.ext
  · exact congrArg ULift.down
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Functor.Monoidal.μ_fst SSet.uliftFunctor.{u + 1, u} X Y) d) ⟨a, b⟩)
  · exact congrArg ULift.down
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Functor.Monoidal.μ_snd SSet.uliftFunctor.{u + 1, u} X Y) d) ⟨a, b⟩)

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeUnit_constant (A : SSet.{u}) (x : A _⦋0⦌) (d : SimplexCategoryᵒᵖ)
    (s : (Δ[0] : SSet.{u}).obj d) :
    ((opFunctor.map (spaceUnit A) ≫ (reversedNerveIso (realizationSingularCategory A)).hom).app d
      ((SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{u}) ⟶ A.op).app d s)) =
      constantLabel (cosimplicialThickening.obj d.unop) (O (realizationSingularCategory A))
        (op (printedYonedaObject x)) := by
  have h := LeanFormalizations.Quasicategories.opFunctor_map_const_vertex x
  let e := SSet.stdSimplex.opIso (⦋0⦌)
  have hs : (SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{u}) ⟶ A.op) ≫
      opFunctor.map (spaceUnit A) ≫ (reversedNerveIso (realizationSingularCategory A)).hom =
      e.inv ≫ opFunctor.map ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ A) ≫ spaceUnit A) ≫
        (reversedNerveIso (realizationSingularCategory A)).hom := by
    rw [Functor.map_comp, h]
    simp [e]
  change ((SSet.const (opObjEquiv.symm x) ≫ opFunctor.map (spaceUnit A) ≫
    (reversedNerveIso (realizationSingularCategory A)).hom).app d) s = _
  rw [hs]
  -- The result is independent of the input to the one-point simplicial set.
  change (reversedNerveIso (realizationSingularCategory A)).hom.app d
    (opObjEquiv.symm ((spaceUnit A).app d
      ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ A).app d
        (opObjEquiv (e.inv.app d s))))) = _
  rw [topUnit_const]
  change (NativeCoherentOpposite.revForward d.unop).comp SSet.{u}
    (enrichedOppositeFunctor (constantLabel _ _ (printedYonedaObject x))) = _
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun i j ↦ ?_)
  simp only [constantLabel, EnrichedOver.constant, enrichedOppositeFunctor, eHomEquiv_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the curried Yoneda map at an original vertex is precisely the
fixed-source enriched Hom nerve, as an equality of simplicial maps. -/
theorem printedYonedaEmbedding_evaluation {A : SSet.{u}} (x : A _⦋0⦌) :
    printedYonedaEmbedding A ≫ evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u} =
      SSet.uliftFunctor.{u + 1, u}.map (topologicalCoherentRealizationAdjunction.unit.app A) ≫
        liftedSimplicialNerveMap (printedYonedaEvaluationLabel x) := by
  rw [comp_evalAtVertex, printedYonedaEmbedding, uncurry_curry]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  change (printedYonedaMap A).app d
      ((Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} A.op A).app d
        ⟨(SSet.const (printedYonedaEvaluationVertex x)).app d s, s⟩) =
    ((spaceUnit A).app d s.down).comp SSet.{u} (printedYonedaEvaluationLabel x)
  rw [liftedProduct_apply, printedYonedaMap_simplex]
  let a : (Δ[0] : SSet.{u}).obj d := (SSet.const (SSet.yonedaEquiv (𝟙 Δ[0]))).app d s.down
  change (SimplicialCategoryProduct.pair
      ((opFunctor.map (spaceUnit A) ≫ (reversedNerveIso _).hom).app d
        ((SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{u}) ⟶ A.op).app d a))
      ((spaceUnit A).app d s.down)).comp SSet.{u} _ = _
  rw [oppositeUnit_constant]
  let B := realizationSingularCategory A
  let D := cosimplicialThickening.obj d.unop
  let F : D ⟶ B := (spaceUnit A).app d s.down
  let T := coherentTwoVariableHom B (rsKan A)
  let G : B ⟶ SimplicialCategoryProduct.obj (O B) B :=
    SimplicialCategoryProduct.pair (constantLabel B (O B) (op (printedYonedaObject x))) (𝟙 B)
  have hPair : SimplicialCategoryProduct.pair (constantLabel D (O B) (op (printedYonedaObject x))) F =
      F ≫ G := by
    apply BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit _ _)
    · change SimplicialCategoryProduct.pair (constantLabel D (O B) (op (printedYonedaObject x))) F ≫
          SimplicialCategoryProduct.π₁ (O B) B = (F ≫ G) ≫ SimplicialCategoryProduct.π₁ (O B) B
      rw [SimplicialCategoryProduct.pair_π₁, Category.assoc]
      dsimp only [G]
      rw [SimplicialCategoryProduct.pair_π₁]
      refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun i j ↦ ?_)
      let z : O B := op (printedYonedaObject x)
      simp only [eqToHom_refl, Category.comp_id]
      let e := eId SSet.{u} z
      change SemiCartesianMonoidalCategory.toUnit (i ⟶[SSet.{u}] j) ≫ e =
        F.map i j ≫ SemiCartesianMonoidalCategory.toUnit (F.obj i ⟶[SSet.{u}] F.obj j) ≫ e
      rw [SemiCartesianMonoidalCategory.comp_toUnit_assoc]
    · change SimplicialCategoryProduct.pair (constantLabel D (O B) (op (printedYonedaObject x))) F ≫
          SimplicialCategoryProduct.π₂ (O B) B = (F ≫ G) ≫ SimplicialCategoryProduct.π₂ (O B) B
      rw [SimplicialCategoryProduct.pair_π₂, Category.assoc]
      dsimp only [G]
      rw [SimplicialCategoryProduct.pair_π₂, Category.comp_id]
  change (SimplicialCategoryProduct.pair (constantLabel D (O B) (op (printedYonedaObject x))) F).comp
    SSet.{u} T = F.comp SSet.{u} (G.comp SSet.{u} T)
  rw [hPair]
  exact EnrichedFunctor.comp_assoc F G T

/-- Given any simplicial parameter, evaluate the actual map of right mapping
spaces by postcomposing its join extension. The resulting family is exactly the
one from the fixed-source enriched Hom nerve, including its two endpoints. -/
theorem printedYonedaRightMappingFamily_evaluation {A : SSet.{u}} (x : A _⦋0⦌)
    {T : SSet.{u + 1}} (a b : (SSet.uliftFunctor.{u + 1, u}.obj A) _⦋0⦌)
    (f : T ⟶ rightMappingSpace a b) :
    (rightMappingSpaceHomEquiv T
      ((printedYonedaEmbedding A).app (op ⦋0⦌) a)
      ((printedYonedaEmbedding A).app (op ⦋0⦌) b)
      (f ≫ rightMappingSpaceMap (printedYonedaEmbedding A) a b)).val ≫
        evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u} =
      (rightMappingSpaceHomEquiv T a b f).val ≫
        (SSet.uliftFunctor.{u + 1, u}.map (topologicalCoherentRealizationAdjunction.unit.app A) ≫
          liftedSimplicialNerveMap (printedYonedaEvaluationLabel x)) := by
  rw [rightMappingSpaceMap_homEquiv, Category.assoc, printedYonedaEmbedding_evaluation]

/-- The space at a target object in the fixed-source restriction is its
enriched Hom from the original source. -/
theorem printedYonedaEvaluationLabel_obj {A : SSet.{u}} (x : A _⦋0⦌)
    (y : realizationSingularCategory A) :
    ((printedYonedaEvaluationLabel x).obj y).obj = (printedYonedaObject x ⟶[SSet.{u}] y) := by
  rfl

/-- The identity of the original realization–singular object, as a vertex
of its simplicial endomorphism space. -/
abbrev printedYonedaIdentity {A : SSet.{u}} (x : A _⦋0⦌) :
    (printedYonedaObject x ⟶[SSet.{u}] printedYonedaObject x) _⦋0⦌ :=
  (eId SSet.{u} (printedYonedaObject x)).app (op ⦋0⦌) PUnit.unit

/-- The actual enriched Hom action of the fixed-source restriction on a
map from the original vertex. The two value spaces are written as enriched Homs. -/
def printedYonedaEvaluationOnHom {A : SSet.{u}} (x : A _⦋0⦌)
    (y : realizationSingularCategory A) :
    (printedYonedaObject x ⟶[SSet.{u}] y) ⟶
      (ihom (printedYonedaObject x ⟶[SSet.{u}] printedYonedaObject x)).obj
        (printedYonedaObject x ⟶[SSet.{u}] y) :=
  (printedYonedaEvaluationLabel x).map (printedYonedaObject x) y

set_option backward.isDefEq.respectTransparency false in
/-- Enriched postcomposition in the fixed-source Yoneda restriction sends
the literal original identity to the input map, in every simplicial degree. -/
theorem printedYonedaEvaluationLabel_identity {A : SSet.{u}} (x : A _⦋0⦌)
    (y : realizationSingularCategory A) :
    printedYonedaEvaluationOnHom x y ≫
      evalAtVertex (printedYonedaIdentity x) (printedYonedaObject x ⟶[SSet.{u}] y) = 𝟙 _ := by
  let a := printedYonedaObject x
  let B := realizationSingularCategory A
  let f := (SimplicialCategoryProduct.pair (constantLabel B (O B) (op a)) (𝟙 B)).map a y
  change (f ≫ MonoidalClosed.curry (homAction (B := B) (op a, a) (op a, y))) ≫
    evalAtVertex (printedYonedaIdentity x) (a ⟶[SSet.{u}] y) = 𝟙 _
  rw [comp_evalAtVertex, uncurry_natural_left, uncurry_curry]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro g
  have hConst :
      (SSet.const (printedYonedaIdentity x) : (a ⟶[SSet.{u}] y) ⟶
        (a ⟶[SSet.{u}] a)).app d g = idAt a d := by
    have h := ConcreteCategory.congr_hom
      ((eId SSet.{u} a).naturality (d.unop.const ⦋0⦌ 0).op) PUnit.unit
    exact h.symm
  change cmp (x := a) (y := a) (z := y) (idAt a d)
      (cmp (x := a) (y := a) (z := y) ((SSet.const (printedYonedaIdentity x)).app d g) g) = g
  rw [hConst, id_cmp, id_cmp]

end

end HigherToposTheory
