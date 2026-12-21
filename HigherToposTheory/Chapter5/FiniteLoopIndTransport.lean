module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter4.FunctorSimplicialSetEquivalences
public import HigherToposTheory.Chapter5.AbelianGroupInfinityIndComparison
public import HigherToposTheory.Chapter5.CompactYonedaInInd
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.AdjointColimitPreservation

/-!
# Transport of the finite-loop obstruction to the printed Ind-subcategory

This is the transport step for HTT Warning 5.3.5.16 (April 2017, printed p. 410).
It uses a comparison equivalence compatible with the actual generator maps;
it does not construct that equivalence or the filtered presentation in the warning.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.FiniteLoopIndTransport

open AbelianGroupInfinityIndComparison (base FG inclusion inclusionNerve inclusionNerve_vertex)
open FiniteLoopIndObstruction (loop loopVertex functionSpaceAb underlyingGroup rationalLoopVertex)

noncomputable section

/-- The literal printed Ind-subcategory of the small nerve of finitely generated groups. -/
abbrev printedInd : SSet.{1} := indObjects base Cardinal.aleph0.{1}

/-- The domain of the printed generator map, lifted into the presheaf universe. -/
abbrev liftedBase : SSet.{1} := (SSet.uliftFunctor.{1, 0}).obj base

/-- The actual printed Yoneda map into the Ind-subcategory. -/
abbrev generatorMap : liftedBase ⟶ printedInd := printedIndYoneda base Cardinal.isRegular_aleph0

/-- The actual functor simplicial set out of the finite loop. -/
abbrev functionSpaceInd : SSet.{1} := (ihom (loop : SSet.{1})).obj printedInd

private def nerveDecoder {K : SSet.{1}} {D : Type 1} [SmallCategory D]
    (f : K ⟶ nerve D) : K.HomotopyCategory ⥤ D :=
  Truncated.HomotopyCategory.descOfTruncation ((SSet.truncation 2).map f)

private theorem finite_included_loop (a : loop ⟶ liftedBase) :
    Module.Finite ℤ (underlyingGroup
      (functionSpaceVertexEquiv loop (nerve FiniteLoopIndObstruction.Ab) (a ≫ inclusionNerve))) := by
  rw [FiniteLoopIndObstruction.underlyingGroup_functionSpaceVertexEquiv]
  -- Identify the lifted vertex with the nerve vertex of its represented module.
  let v := a.app (op ⦋0⦌) loopVertex
  let G : FG := nerveEquiv v.down
  have hx : ULift.up (nerveEquiv.symm G) = a.app (op ⦋0⦌) loopVertex := by
    apply ULift.ext
    exact nerveEquiv.symm_apply_apply v.down
  have hi : inclusionNerve.app (op ⦋0⦌) (a.app (op ⦋0⦌) loopVertex) =
      nerveEquiv.symm (AsSmall.up.obj (inclusion.obj G)) :=
    (congrArg (fun x : liftedBase _⦋0⦌ ↦ inclusionNerve.app (op ⦋0⦌) x) hx).symm.trans
      (inclusionNerve_vertex G)
  have hm : Module.Finite ℤ ((AsSmall.down (C := ModuleCat.{0} ℤ)).obj
      (nerveEquiv (nerveEquiv.symm
        (AsSmall.up.obj (inclusion.obj G) : FiniteLoopIndObstruction.Ab)))) := by
    rw [Equiv.apply_symm_apply]
    exact ((FGModuleRepr.embed ℤ).obj G).property
  exact hi.symm ▸ hm

private theorem finite_of_homotopic_loop {f g : loop ⟶ nerve FiniteLoopIndObstruction.Ab} (h : AreHomotopic f g)
    (hg : Module.Finite ℤ (underlyingGroup (functionSpaceVertexEquiv loop (nerve FiniteLoopIndObstruction.Ab) g))) :
    Module.Finite ℤ (underlyingGroup (functionSpaceVertexEquiv loop (nerve FiniteLoopIndObstruction.Ab) f)) := by
  rw [FiniteLoopIndObstruction.underlyingGroup_functionSpaceVertexEquiv] at hg ⊢
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h
  obtain ⟨e⟩ := h
  let C := Cat.of FiniteLoopIndObstruction.Ab
  let D := (loop : SSet.{1}).HomotopyCategory ⥤ FiniteLoopIndObstruction.Ab
  let d := nerveDecoder (D := D) (FiniteLoopIndObstruction.functorNerveIso loop C).hom
  have hd (a : loop ⟶ nerve FiniteLoopIndObstruction.Ab) :
      (d.obj (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv loop (nerve FiniteLoopIndObstruction.Ab) a))).obj
        (SSet.HomotopyCategory.mk loopVertex) = nerveEquiv (a.app (op ⦋0⦌) loopVertex) := by
    change (nerveEquiv ((FiniteLoopIndObstruction.functorNerveIso loop C).hom.app (op ⦋0⦌)
      (functionSpaceVertexEquiv loop (nerve FiniteLoopIndObstruction.Ab) a))).obj _ = _
    exact congrArg (fun F : D ↦ F.obj (SSet.HomotopyCategory.mk loopVertex))
      (FiniteLoopIndObstruction.functorNerveIso_vertex loop C a)
  let ev : D ⥤ ModuleCat.{0} ℤ :=
    (CategoryTheory.evaluation _ _).obj (SSet.HomotopyCategory.mk loopVertex) ⋙ AsSmall.down
  let i := ev.mapIso (d.mapIso e)
  have hi : (AsSmall.down (C := ModuleCat.{0} ℤ)).obj
        (nerveEquiv (g.app (op ⦋0⦌) loopVertex)) ≅
      (AsSmall.down (C := ModuleCat.{0} ℤ)).obj
        (nerveEquiv (f.app (op ⦋0⦌) loopVertex)) :=
    eqToIso (congrArg AsSmall.down.obj (hd g).symm) ≪≫ i.symm ≪≫
      eqToIso (congrArg AsSmall.down.obj (hd f))
  let := hg
  exact Module.Finite.of_surjective hi.hom.hom (ConcreteCategory.bijective_of_isIso hi.hom).2

/-- A generator loop, transported by the literal map `E`, has finitely generated
underlying group. The square need only commute up to equivalence of functors. -/
theorem finite_transported_generator_loop (E : printedInd ⟶ nerve FiniteLoopIndObstruction.Ab)
    (hgen : AreHomotopic (generatorMap ≫ E) inclusionNerve)
    (a : loop ⟶ liftedBase) :
    Module.Finite ℤ (underlyingGroup (((ihom (loop : SSet.{1})).map E).app (op ⦋0⦌)
      (functionSpaceVertexEquiv loop printedInd (a ≫ generatorMap)))) := by
  rw [functionSpaceVertexEquiv_post, Category.assoc]
  exact finite_of_homotopic_loop (hgen.comp_left a) (finite_included_loop a)

/-- Transport the supplied cone without changing its indexing shape. If its apex
maps to the original rational-division vertex and its stages come from loops of
printed generators, it is not a colimit. A strict generator square is a special
case of `hgen`, by `AreHomotopic.refl`. -/
theorem no_filteredColimit {J : SSet.{1}} (hJ : IsKappaFiltered J Cardinal.aleph0.{1})
    (E : printedInd ⟶ nerve FiniteLoopIndObstruction.Ab) (hE : SimplicialMap.IsCategoricalEquivalence E)
    (hgen : AreHomotopic (generatorMap ≫ E) inclusionNerve)
    {n : ℕ} (hn : 1 < n) (q : simplicialRightCone J ⟶ functionSpaceInd)
    (hapex : ((ihom (loop : SSet.{1})).map E).app (op ⦋0⦌)
      (q.app (op ⦋0⦌) (simplicialRightConeVertex J)) = rationalLoopVertex n)
    (hstages : ∀ v : J _⦋0⦌, ∃ a : loop ⟶ liftedBase,
      (simplicialRightConeDiagram.app J ≫ q).app (op ⦋0⦌) v =
        functionSpaceVertexEquiv loop printedInd (a ≫ generatorMap)) :
    ¬ IsColimitDiagram q := by
  let F := (ihom (loop : SSet.{1})).map E
  have : (printedPresheaves base).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : printedInd.Quasicategory := fullSubcategory_quasicategory _
  have : functionSpaceInd.Quasicategory := functorSimplicialSet_quasicategory _ _
  have : functionSpaceAb.Quasicategory := functorSimplicialSet_quasicategory _ _
  have hF : SimplicialMap.IsCategoricalEquivalence F := hE.functorSimplicialSet_postcomp loop
  intro hcol
  apply FiniteLoopIndObstruction.no_filteredColimit hJ hn (q ≫ F) hapex _
    ((isColimitDiagram_comp_iff_of_isCategoricalEquivalence hF q).2 hcol)
  intro v
  obtain ⟨a, ha⟩ := hstages v
  rw [← Category.assoc]
  change Module.Finite ℤ (underlyingGroup (F.app (op ⦋0⦌)
    ((simplicialRightConeDiagram.app J ≫ q).app (op ⦋0⦌) v)))
  rw [ha]
  exact finite_transported_generator_loop E hgen a

end

end HigherToposTheory.FiniteLoopIndTransport
