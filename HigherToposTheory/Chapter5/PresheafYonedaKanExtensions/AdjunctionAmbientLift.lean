module

public import HigherToposTheory.Chapter5.AdjointKanExtension
public import HigherToposTheory.Chapter2.HomotopicMorphisms
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import all HigherToposTheory.Chapter4.PointedMappingFiberComparison
import all HigherToposTheory.Chapter5.AdjointKanExtension
import all HigherToposTheory.Chapter5.AdjunctionUnit
import all HigherToposTheory.Chapter5.QuasicategoryAdjunction
import LeanFormalizations.Quasicategories.CartesianInverseEdges
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CocartesianULift
import all HigherToposTheory.Chapter4.RelativeColimitCocartesianHomotopy
import all HigherToposTheory.Chapter1.GeometricRealizationUniverse
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import LeanFormalizations.Quasicategories.CartesianComposition
import LeanFormalizations.Quasicategories.CartesianLastOuterHorn

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

namespace AdjunctionAmbientLift

noncomputable section

private abbrev L := SSet.uliftFunctor.{v,u}

set_option backward.isDefEq.respectTransparency false in
private theorem uliftLastOuterHornFinalEdge (n : ℕ) :
    (uliftStdIso.{u,v} ⦋1⦌).hom ≫ lastOuterHornFinalEdge.{max u v} n =
      L.map (lastOuterHornFinalEdge.{u} n) ≫ (uliftHornIso.{u,v} (0 + n + 2) (Fin.last _)).hom := by
  apply (cancel_mono (horn (0 + n + 2) (Fin.last _)).ι).1
  rw [Category.assoc, Category.assoc, uliftHornIso_ι,
    ← Functor.map_comp_assoc, lastOuterHornFinalEdge_comp_inclusion, lastOuterHornFinalEdge_comp_inclusion]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem isCartesianEdge_ulift {X Y : SSet.{u}} (p : X ⟶ Y) (e : (Δ[1] : SSet.{u}) ⟶ X)
    (he : LeanFormalizations.Quasicategories.IsCartesianEdge p e) :
    LeanFormalizations.Quasicategories.IsCartesianEdge (L.{u,v}.map p) ((uliftStdIso.{u,v} ⦋1⦌).inv ≫ L.map e) := by
  apply (LeanFormalizations.Quasicategories.isCartesianEdge_iff_hasLift_lastOuterHorn _ _).2
  intro n d c sq hed
  let m := 0 + n + 2
  let A := uliftHornIso.{u,v} m (Fin.last m)
  let B := uliftStdIso.{u,v} ⦋m⦌
  let C := uliftStdIso.{u,v} ⦋1⦌
  let ff := fullyFaithfulSSetULift.{u,v}
  let d₀ := ff.preimage (A.hom ≫ d)
  let c₀ := ff.preimage (B.hom ≫ c)
  have hs : d₀ ≫ p = (horn m (Fin.last m)).ι ≫ c₀ := by
    apply ff.map_injective
    rw [Functor.map_comp, Functor.map_comp, ff.map_preimage, ff.map_preimage,
      Category.assoc, sq.w, ← Category.assoc, uliftHornIso_ι, Category.assoc]
  have hd : lastOuterHornFinalEdge n ≫ d₀ = e := by
    apply ff.map_injective
    rw [Functor.map_comp, ff.map_preimage, ← Category.assoc, ← uliftLastOuterHornFinalEdge,
      Category.assoc, hed]
    exact C.hom_inv_id_assoc _
  obtain ⟨t⟩ := ((LeanFormalizations.Quasicategories.isCartesianEdge_iff_hasLift_lastOuterHorn p e).1 he n ⟨hs⟩ hd).exists_lift
  refine ⟨⟨B.inv ≫ L.map t.l, ?_, ?_⟩⟩
  · apply (cancel_epi A.hom).1
    rw [← Category.assoc, uliftHornIso_ι, Category.assoc, B.hom_inv_id_assoc,
      ← Functor.map_comp, t.fac_left, ff.map_preimage]
  · rw [Category.assoc, ← Functor.map_comp, t.fac_right, ff.map_preimage, B.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem innerFibration_ulift {X Y : SSet.{u}} (p : X ⟶ Y) [InnerFibration p] :
    InnerFibration (L.{u,v}.map p) := by
  apply (innerFibration_iff _).2
  rintro _ _ _ ⟨i, h₀, hn⟩
  rename_i n
  refine ⟨?_⟩
  intro d c sq
  let A := uliftHornIso.{u,v} _ i
  let B := uliftStdIso.{u,v} ⦋n + 2⦌
  let ff := fullyFaithfulSSetULift.{u,v}
  let d₀ := ff.preimage (A.hom ≫ d)
  let c₀ := ff.preimage (B.hom ≫ c)
  have hs : d₀ ≫ p = (horn _ i).ι ≫ c₀ := by
    apply ff.map_injective
    rw [Functor.map_comp, Functor.map_comp, ff.map_preimage, ff.map_preimage,
      Category.assoc, sq.w, ← Category.assoc, uliftHornIso_ι, Category.assoc]
  obtain ⟨t⟩ := (((innerFibration_iff p).1 inferInstance _ (horn_ι_mem_innerHornInclusions h₀ hn)).sq_hasLift
    (⟨hs⟩ : CommSq d₀ (horn _ i).ι p c₀)).exists_lift
  refine ⟨⟨B.inv ≫ L.map t.l, ?_, ?_⟩⟩
  · apply (cancel_epi A.hom).1
    rw [← Category.assoc, uliftHornIso_ι, Category.assoc, B.hom_inv_id_assoc,
      ← Functor.map_comp, t.fac_left, ff.map_preimage]
  · rw [Category.assoc, ← Functor.map_comp, t.fac_right, ff.map_preimage, B.inv_hom_id_assoc]

open IntervalCorrespondence

private abbrev intervalIso := stdSimplexULiftIso.{u,v}.app ⦋1⦌
private abbrev pointIso := stdSimplexULiftIso.{u,v}.app ⦋0⦌

private theorem intervalIso_eq : intervalIso.{u,v} = uliftStdIso.{u,v} ⦋1⦌ := by
  apply Iso.ext
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  unfold intervalIso stdSimplexULiftIso uliftStdIso
  rfl

private def liftTime {X : SSet.{u}} (p : X ⟶ Δ[1]) : L.{u,v}.obj X ⟶ Δ[1] :=
  L.map p ≫ intervalIso.hom

private theorem liftPoint (k : Fin 2) :
    L.map (SSet.const (stdSimplex.obj₀Equiv.symm k) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ intervalIso.{u,v}.hom =
      pointIso.{u,v}.hom ≫ (SSet.const (stdSimplex.obj₀Equiv.symm k) : (Δ[0] : SSet.{max u v}) ⟶ Δ[1]) := by
  fin_cases k
  · change L.map (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ intervalIso.hom =
      pointIso.hom ≫ SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))
    rw [← stdSimplex.δ_one_eq_const, ← stdSimplex.δ_one_eq_const]
    exact stdSimplexULiftIso.{u,v}.hom.naturality (SimplexCategory.δ (1 : Fin 2))
  · change L.map (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ intervalIso.hom =
      pointIso.hom ≫ SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))
    rw [← stdSimplex.δ_zero_eq_const, ← stdSimplex.δ_zero_eq_const]
    exact stdSimplexULiftIso.{u,v}.hom.naturality (SimplexCategory.δ (0 : Fin 2))

private instance : PreservesLimitsOfSize.{0,0} L.{u,v} where
  preservesLimitsOfShape {J} _ := by
    change PreservesLimitsOfShape J SSet.uliftFunctor.{v,u}
    unfold SSet.uliftFunctor SimplicialObject.whiskering
    infer_instance

private def fiberIso {X : SSet.{u}} (p : X ⟶ Δ[1]) (k : Fin 2) :
    L.{u,v}.obj (correspondenceFiber p k) ≅ correspondenceFiber (liftTime.{u,v} p) k :=
  PreservesPullback.iso _ _ _ ≪≫ pullbackMapIso (Iso.refl _) pointIso intervalIso
    (Category.id_comp _).symm (liftPoint k)

@[reassoc]
private theorem fiberIso_fst {X : SSet.{u}} (p : X ⟶ Δ[1]) (k : Fin 2) :
    (fiberIso.{u,v} p k).hom ≫ pullback.fst _ _ =
      L.map (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm k) : Δ[0] ⟶ Δ[1])) := by
  simp [fiberIso, pullbackMapIso]

/-- The literal lifted correspondence retains both prescribed endpoints. -/
private abbrev liftCorrespondence {C D : SSet.{u}} (M : IntervalCorrespondence C D) :
    IntervalCorrespondence ((SSet.uliftFunctor.{v,u}).obj C) ((SSet.uliftFunctor.{v,u}).obj D) where
  total := L.obj M.total
  projection := liftTime M.projection
  source := L.map M.source ≫ (fiberIso M.projection 0).hom
  target := L.map M.target ≫ (fiberIso M.projection 1).hom
  sourceEquivalence := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_uliftFunctor_map M.sourceEquivalence) (categoricalEquivalences.of_isIso _)
  targetEquivalence := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_uliftFunctor_map M.targetEquivalence) (categoricalEquivalences.of_isIso _)

@[simp]
private theorem liftCorrespondence_sourceInclusion {C D : SSet.{u}} (M : IntervalCorrespondence C D) :
    (liftCorrespondence.{u,v} M).sourceInclusion = (SSet.uliftFunctor.{v,u}).map M.sourceInclusion := by
  simp only [IntervalCorrespondence.sourceInclusion, liftCorrespondence, Category.assoc, fiberIso_fst, Functor.map_comp]

@[simp]
private theorem liftCorrespondence_targetInclusion {C D : SSet.{u}} (M : IntervalCorrespondence C D) :
    (liftCorrespondence.{u,v} M).targetInclusion = (SSet.uliftFunctor.{v,u}).map M.targetInclusion := by
  simp only [IntervalCorrespondence.targetInclusion, liftCorrespondence, Category.assoc, fiberIso_fst, Functor.map_comp]

private theorem liftTime_innerFibration {X : SSet.{u}} (p : X ⟶ Δ[1]) [InnerFibration p] :
    InnerFibration (liftTime.{u,v} p) :=
  ⟨innerFibrations.comp_mem _ _ ((innerFibration_iff _).1 (innerFibration_ulift p))
    (innerFibrations.of_isIso _)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem liftIntervalFace (T : SSet.{u}) (k : Fin 2) :
    intervalFace (L.{u,v}.obj T) k ≫ (liftCylinderIso.{u,v} T).inv = L.map (intervalFace T k) := by
  apply (cancel_mono (liftCylinderIso.{u,v} T).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  fin_cases k
  · exact (liftCylinderIso_ι₀.{u,v} T).symm
  · exact (liftCylinderIso_ι₁.{u,v} T).symm

private def liftPrism {T X : SSet.{u}} (a : T ⊗ (Δ[1] : SSet.{u}) ⟶ X) :
    L.{u,v}.obj T ⊗ (Δ[1] : SSet.{max u v}) ⟶ L.obj X :=
  (liftCylinderIso T).inv ≫ L.map a

@[reassoc]
private theorem liftPrism_face {T X : SSet.{u}} (a : T ⊗ (Δ[1] : SSet.{u}) ⟶ X) (k : Fin 2) :
    intervalFace (L.{u,v}.obj T) k ≫ liftPrism.{u,v} a = L.map (intervalFace T k ≫ a) := by
  rw [liftPrism, ← Category.assoc, liftIntervalFace, Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem liftPrism_over {T X : SSet.{u}} {p : X ⟶ Δ[1]} {a : T ⊗ (Δ[1] : SSet.{u}) ⟶ X}
    (h : a ≫ p = snd T Δ[1]) : liftPrism.{u,v} a ≫ liftTime.{u,v} p = snd _ _ := by
  rw [liftPrism, liftTime, Category.assoc, ← Category.assoc (L.map a), ← Functor.map_comp, h]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨x⟩, ⟨t⟩⟩
  unfold liftCylinderIso intervalIso stdSimplexULiftIso
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem liftPrism_edge {T X : SSet.{u}} (a : T ⊗ (Δ[1] : SSet.{u}) ⟶ X) (x : T _⦋0⦌) :
    intervalEdge (ULift.up.{v} x) ≫ liftPrism.{u,v} a = intervalIso.inv ≫ L.map (intervalEdge x ≫ a) := by
  rw [liftPrism, Functor.map_comp, ← Category.assoc, ← Category.assoc]
  congr 1

set_option backward.isDefEq.respectTransparency false in
private def liftCylinder {C D T : SSet.{u}} (M : IntervalCorrespondence C D)
    {a b : T ⟶ M.total} (H : M.Cylinder a b) :
    (liftCorrespondence.{u,v} M).Cylinder (L.map a) (L.map b) where
  hom := liftPrism H.hom
  over := liftPrism_over H.over
  atSource := (liftPrism_face H.hom 0).trans (congrArg L.map H.atSource)
  atTarget := (liftPrism_face H.hom 1).trans (congrArg L.map H.atTarget)

private theorem liftCocartesian {X : SSet.{u}} (p : X ⟶ Δ[1]) (e : (Δ[1] : SSet.{u}) ⟶ X)
    (he : IsCocartesianEdge p e) :
    IsCocartesianEdge (liftTime.{u,v} p) (intervalIso.inv ≫ L.map e) := by
  apply (isCocartesianEdge_iff_shared _ _).2
  let E := intervalIso.{u,v}.inv ≫ L.map e
  have h : LeanFormalizations.Quasicategories.IsCocartesianEdge (L.map p) E := by
    dsimp only [E]
    rw [intervalIso_eq]
    exact isCocartesianEdge_ulift.{u,v} p e ((isCocartesianEdge_iff_shared _ _).1 he)
  exact LeanFormalizations.Quasicategories.isCocartesianEdge_comp (L.map p) intervalIso.hom E h
    (isCocartesianEdge_of_leftFibrations _ (rlp_of_isIso _ _) _)

private theorem liftCartesian {X : SSet.{u}} (p : X ⟶ Δ[1]) (e : (Δ[1] : SSet.{u}) ⟶ X)
    (he : HigherToposTheory.IsCartesianEdge p e) :
    HigherToposTheory.IsCartesianEdge (liftTime.{u,v} p) (intervalIso.inv ≫ L.map e) := by
  apply (isCartesianEdge_iff_shared _ _).2
  let E := intervalIso.{u,v}.inv ≫ L.map e
  have h : LeanFormalizations.Quasicategories.IsCartesianEdge (L.map p) E := by
    dsimp only [E]
    rw [intervalIso_eq]
    exact isCartesianEdge_ulift.{u,v} p e ((isCartesianEdge_iff_shared _ _).1 he)
  exact LeanFormalizations.Quasicategories.isCartesianEdge_comp (L.map p) intervalIso.hom E h
    (isCartesianEdge_of_rightFibrations _ (rlp_of_isIso _ _) _)


set_option backward.isDefEq.respectTransparency false in
private theorem isCartesianFibration_of_associatedRight {C D : SSet.{u}}
    (M : IntervalCorrespondence C D) [IsIso M.target] [InnerFibration M.projection]
    {g : D ⟶ C} (hg : M.IsAssociatedRight g) : IsCartesianFibration M.projection := by
  obtain ⟨G, hG⟩ := hg
  apply (isCartesianFibration_iff_shared _).2
  refine ⟨mem_innerFibrations _, ?_⟩
  intro x j hx
  rcases intervalEdge_eq_id_or_const j with rfl | ⟨i, rfl⟩
  · let x₁ : (Δ[0] : SSet.{u}) ⟶ correspondenceFiber M.projection 1 :=
      pullback.lift x (𝟙 _) (by simpa only [Category.id_comp, stdSimplex.δ_zero_eq_const,
        Category.comp_id] using hx)
    let y := x₁ ≫ inv M.target
    let d := SSet.yonedaEquiv y
    have hy : (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D) ≫ M.targetInclusion = x := by
      rw [← SSet.yonedaEquiv_symm_zero]
      change SSet.yonedaEquiv.symm (SSet.yonedaEquiv y) ≫ M.targetInclusion = x
      rw [Equiv.symm_apply_apply]
      change (x₁ ≫ inv M.target) ≫ (M.target ≫ pullback.fst _ _) = x
      rw [Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_fst]
    refine ⟨intervalEdge d ≫ G.hom, ?_, ?_, (isCartesianEdge_iff_shared _ _).1 (hG d)⟩
    · have h : stdSimplex.δ (0 : Fin 2) ≫ intervalEdge d = SSet.const d ≫ intervalFace D 1 := by
        apply CartesianMonoidalCategory.hom_ext <;>
          simp [intervalEdge, intervalFace, SSet.comp_const, stdSimplex.δ_zero_eq_const]
      rw [← Category.assoc, h, Category.assoc, G.atTarget, hy]
    · rw [Category.assoc, G.edge_over]
  · let v := SSet.yonedaEquiv x
    have hv : SSet.const v = x := by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    let : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
    refine ⟨SSet.const v, ?_, ?_, (isCartesianEdge_iff_shared _ _).1
      (isPCartesianEdge_const M.projection v)⟩
    · rwa [SSet.comp_const]
    · rw [SSet.const_comp]
      have hx' : x ≫ M.projection = SSet.const (stdSimplex.obj₀Equiv.symm i) := hx.trans (SSet.comp_const _ _)
      have h := congrArg SSet.yonedaEquiv hx'
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
      exact congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ (SSet.const z : (Δ[1] : SSet.{u}) ⟶ Δ[1])) h

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The universe lift carries the original associated functors to the
associated functors in the lifted strict interval. -/
theorem isQuasicategoryLeftAdjoint_ulift {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} (h : IsQuasicategoryLeftAdjoint f g) :
    IsQuasicategoryLeftAdjoint ((SSet.uliftFunctor.{v,u}).map f) ((SSet.uliftFunctor.{v,u}).map g) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 h
  let M := CartesianIntervalCorrespondence.correspondence g
  let R := liftCorrespondence.{u,v} M
  let : (L.{u,v}.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : (L.{u,v}.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  let : InnerFibration M.projection := (CartesianIntervalCorrespondence.isCartesianFibration_correspondence g).innerFibration
  let : InnerFibration R.projection := liftTime_innerFibration M.projection
  let : IsIso R.source := inferInstanceAs (IsIso (L.map M.source ≫ (fiberIso M.projection 0).hom))
  let : IsIso R.target := inferInstanceAs (IsIso (L.map M.target ≫ (fiberIso M.projection 1).hom))
  obtain ⟨F, T, h₂, h₀, h₁, _⟩ := exists_unitCylinder η
  have hF := (isUnit_iff_cylinderComponent_isCocartesian η F T h₂ h₀ h₁).1 hη
  let G := CartesianIntervalCorrespondence.associatedRightCylinder g
  have hR : R.IsAssociatedRight (L.map g) := by
    let J := liftCylinder M G
    let H : R.Cylinder (L.map g ≫ R.sourceInclusion) R.targetInclusion :=
      ⟨J.hom, J.over, by rw [J.atSource, liftCorrespondence_sourceInclusion, Functor.map_comp],
        J.atTarget.trans (liftCorrespondence_targetInclusion M).symm⟩
    refine ⟨H, ?_⟩
    rintro ⟨x⟩
    have h : HigherToposTheory.IsCartesianEdge (liftTime.{u,v} M.projection)
        (intervalEdge (ULift.up.{v} x) ≫ liftPrism.{u,v} G.hom) := by
      rw [liftPrism_edge]
      exact liftCartesian.{u,v} M.projection _ (CartesianIntervalCorrespondence.associatedRightCylinder_edge_isCartesian g x)
    exact h
  have hL : R.IsAssociatedLeft (L.map f) := by
    let J := liftCylinder M F
    let H : R.Cylinder R.sourceInclusion (L.map f ≫ R.targetInclusion) :=
      ⟨J.hom, J.over, J.atSource.trans (liftCorrespondence_sourceInclusion M).symm,
        by rw [J.atTarget, liftCorrespondence_targetInclusion, Functor.map_comp]⟩
    refine ⟨H, ?_⟩
    rintro ⟨x⟩
    have h : IsCocartesianEdge (liftTime.{u,v} M.projection)
        (intervalEdge (ULift.up.{v} x) ≫ liftPrism.{u,v} F.hom) := by
      rw [liftPrism_edge]
      exact liftCocartesian.{u,v} M.projection _ (hF x)
    exact h
  exact ⟨⟨R, inferInstance, inferInstance, isCartesianFibration_of_associatedRight R hR,
    R.isCocartesianFibration_of_associatedLeft hL⟩, hL, hR⟩

/-- Homotopy of the displayed original functors is preserved by their actual
simplicial universe lifts. -/
theorem areHomotopic_ulift {C D : SSet.{u}} [D.Quasicategory] {f g : C ⟶ D}
    (h : AreHomotopic f g) : AreHomotopic ((SSet.uliftFunctor.{v,u}).map f) ((SSet.uliftFunctor.{v,u}).map g) := by
  rw [areHomotopic_iff_functionSpaceIsoClass_eq] at h ⊢
  exact functionSpaceIsoClass_ulift_eq h

end

end AdjunctionAmbientLift

end HigherToposTheory
