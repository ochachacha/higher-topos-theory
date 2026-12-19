module

public import HigherToposTheory.Chapter1.SimplicialNerveFibrations
public import HigherToposTheory.Chapter2.OrdinalStraightening
public import HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import all HigherToposTheory.Chapter5.CartesianCorrespondenceRepresentability

import all HigherToposTheory.Chapter2.OrdinalStraightening
import all HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import HigherToposTheory.Chapter2.CoherentNerveRightMapping
import HigherToposTheory.Chapter4.CategoricalIntervals
import HigherToposTheory.Chapter1.SimplicialGeometricOrdinaryAction
import all LeanFormalizations.Quasicategories.EnrichedEquivalence
import LeanFormalizations.Quasicategories.SimplicialEnrichedCollageProduct

/-!
# Fibrant simplicial correspondences

[HTT Proposition 5.2.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=370)
compares Cartesian lifts of the coherent nerve projection with composition
in the original simplicial category.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (isTerminalTensorUnit)
open CategoryTheory.Functor.LaxMonoidal (ε μ μ_natural tensorHom_ε_comp_μ_assoc)
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp realizedHom realizedHomMap
  vertex vertex_map)
open SSet.modelCategoryQuillen
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "L" => toSimplicialGeometricHomotopyCategory
local notation "vtx" => SimplicialMap.homotopyEnrichmentVertex
local notation "R" => coherentRealization
local notation "v" => coherentRealizationObjectsIso
local notation "N" => simplicialNerveFunctor

/-- The ordinary interval with its discrete simplicial enrichment. -/
abbrev discreteSimplicialInterval := discreteSimplicialCategory (Cat.of (ULift.{u} (Fin 2)))

/-- The nerve of the discretely enriched interval is the standard one-simplex. -/
def discreteSimplicialIntervalNerveIso :
    simplicialNerveFunctor.obj discreteSimplicialInterval.{u} ≅ (Δ[1] : SSet.{u}) :=
  discreteOrdinalNerveIso (ULift.{u} (Fin 2)) ≪≫ (stdSimplex.isoNerve 1).symm

/-- The endpoint of a vertex in the discretely enriched interval. -/
def discreteSimplicialIntervalEndpoint (x : discreteSimplicialInterval.{u}) : Fin 2 :=
  (show ULift.{u} (Fin 2) from x).down

/-- The coherent nerve projection of the original simplicial correspondence. -/
def simplicialCorrespondenceProjection {M : SmallSimplicialCategory.{u}}
    (p : M ⟶ discreteSimplicialInterval.{u}) : simplicialNerveFunctor.obj M ⟶ (Δ[1] : SSet.{u}) :=
  simplicialNerveFunctor.map p ≫ discreteSimplicialIntervalNerveIso.hom

private theorem discreteSimplicialIntervalNerveIso_vertex
    (x : (simplicialNerveFunctor.obj discreteSimplicialInterval.{u}) _⦋0⦌) :
    discreteSimplicialIntervalNerveIso.hom.app (op ⦋0⦌) x =
      stdSimplex.obj₀Equiv.symm (discreteSimplicialIntervalEndpoint (coherentNerveVertexEquiv _ x)) := by
  apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]
  change ((((discreteOrdinalNerveIso (ULift.{u} (Fin 2))).hom.app (op ⦋0⦌)) x).obj 0).down = _
  rfl

/-- Postcompose in the given simplicial enrichment by the specified point of a Hom. -/
def simplicialCorrespondencePostcompose {M : SmallSimplicialCategory.{u}} (x : M) {y z : M}
    (g : 𝟙_ SSet.{u} ⟶ (y ⟶[SSet.{u}] z)) : (x ⟶[SSet.{u}] y) ⟶ (x ⟶[SSet.{u}] z) :=
  eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet x) (ForgetEnrichment.homOf SSet g)

set_option backward.isDefEq.respectTransparency false in
private theorem map_simplicialCorrespondencePostcompose {M : SmallSimplicialCategory.{u}}
    (x : M) {y z : M} (g : 𝟙_ SSet.{u} ⟶ (y ⟶[SSet.{u}] z)) :
    (L).map (simplicialCorrespondencePostcompose x g) =
      eHomWhiskerLeft H
        (ForgetEnrichment.of H (C := simplicialGeometricHomotopyEnrichment M) x)
        (ForgetEnrichment.homOf H (C := simplicialGeometricHomotopyEnrichment M)
          (X := y) (Y := z) (ε L ≫ (L).map g)) := by
  let A := (x ⟶[SSet.{u}] y)
  let B := (y ⟶[SSet.{u}] z)
  let m := eComp SSet.{u} x y z
  change (L).map ((ρ_ A).inv ≫ A ◁ g ≫ m) =
    (ρ_ ((L).obj A)).inv ≫ (L).obj A ◁ (ε L ≫ (L).map g) ≫ μ L A B ≫ (L).map m
  have hε : (L).obj A ◁ ε L ≫ μ L A (𝟙_ SSet.{u}) =
      (ρ_ ((L).obj A)).hom ≫ (L).map (ρ_ A).inv := by
    simpa only [id_tensorHom, MonoidalCategory.id_whiskerRight, Category.id_comp] using
      Functor.LaxMonoidal.tensorHom_ε_comp_μ L (𝟙 ((L).obj A))
  rw [MonoidalCategory.whiskerLeft_comp_assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
    reassoc_of% hε,
    Iso.inv_hom_id_assoc, Functor.map_comp, Functor.map_comp]

theorem simplicialCorrespondenceProjection_vertex {M : SmallSimplicialCategory.{u}}
    (p : M ⟶ discreteSimplicialInterval.{u}) (x : (simplicialNerveFunctor.obj M) _⦋0⦌) :
    (simplicialCorrespondenceProjection p).app (op ⦋0⦌) x =
      stdSimplex.obj₀Equiv.symm
        (discreteSimplicialIntervalEndpoint (p.obj (coherentNerveVertexEquiv M x))) := by
  change discreteSimplicialIntervalNerveIso.hom.app (op ⦋0⦌)
    ((simplicialNerveFunctor.map p).app (op ⦋0⦌) x) = _
  rw [discreteSimplicialIntervalNerveIso_vertex, coherentNerveVertexEquiv_naturality]

private theorem fibration_simplicialCorrespondence_map {M : SmallSimplicialCategory.{u}}
    (p : M ⟶ discreteSimplicialInterval.{u}) (hM : ∀ x y : M, (x ⟶[SSet.{u}] y).KanComplex)
    (x y : M) : Fibration (p.map x y) := by
  by_cases h : (show ULift.{u} (Fin 2) from p.obj x) ≤ (show ULift.{u} (Fin 2) from p.obj y)
  · exact (isFibrant_iff_of_isTerminal _ (discreteOrdinalHomTerminal h)).1 (hM x y)
  · have hY := discreteOrdinalHomInitial (lt_of_not_ge h)
    have hX : IsInitial (x ⟶[SSet.{u}] y) :=
      SSet.isInitialOfNotNonempty (fun ⟨a⟩ ↦ (lt_of_not_ge h).not_ge
        (@leOfHom (ULift.{u} (Fin 2)) _ (p.obj x) (p.obj y) ((p.map x y).app (op ⦋0⦌) a)))
    have : IsIso (p.map x y) := isIso_of_isInitial hX hY _
    infer_instance

/-- Coherent nerve projections of fibrant simplicial correspondences are inner fibrations. -/
theorem simplicialCorrespondenceProjection_innerFibration {M : SmallSimplicialCategory.{u}}
    (p : M ⟶ discreteSimplicialInterval.{u}) (hM : ∀ x y : M, (x ⟶[SSet.{u}] y).KanComplex) :
    InnerFibration (simplicialCorrespondenceProjection p) := by
  have hp := simplicialNerveMap_innerFibration p (fibration_simplicialCorrespondence_map p hM)
  rw [innerFibration_iff] at hp ⊢
  exact innerFibrations.comp_mem _ _ hp (innerFibrations.of_isIso _)

private abbrev thickIntervalPoint (i : Fin 2) : cosimplicialThickening.{u}.obj ⦋1⦌ := ⟨⟨i⟩⟩

private abbrev intervalForwardPoint :
    𝟙_ SSet.{u} ⟶ (thickIntervalPoint.{u} 0 ⟶[SSet.{u}] thickIntervalPoint.{u} 1) :=
  SimplicialThickening.pathVertex (show (0 : Fin 2) ≤ 1 by decide)

private abbrev nerveEdgeObject {M : SmallSimplicialCategory.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj M) (i : Fin 2) : M :=
  (SSet.yonedaEquiv f).obj (thickIntervalPoint i)

set_option backward.isDefEq.respectTransparency false in
private theorem nerveEdgeObject_vertex {M : SmallSimplicialCategory.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj M) (i : Fin 2) :
    coherentNerveVertexEquiv M (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) =
      nerveEdgeObject f i := by
  rw [coherentNerveVertexEquiv_eval]
  fin_cases i
  · have h := stdSimplex.yonedaEquiv_δ_comp f (1 : Fin 2)
    rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
    exact congrArg (fun g : (simplicialNerveFunctor.obj M) _⦋0⦌ ↦ g.obj ⟨⟨0⟩⟩) h
  · have h := stdSimplex.yonedaEquiv_δ_comp f (0 : Fin 2)
    rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
    exact congrArg (fun g : (simplicialNerveFunctor.obj M) _⦋0⦌ ↦ g.obj ⟨⟨0⟩⟩) h

private def intervalOrdinaryFunctor {M : SmallSimplicialCategory.{u}} {x y : M}
    (f : 𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] y)) : ULift.{u} (Fin 2) ⥤ ForgetEnrichment SSet.{u} M :=
  let down : ULift.{u} (Fin 2) ⥤ Fin 2 :=
    (show Monotone ULift.down from fun _ _ h ↦ h).functor
  down ⋙ ComposableArrows.mk₁ (ForgetEnrichment.homOf SSet.{u} (C := M) (X := x) (Y := y) f)

private def nerveEdgeOfHom {M : SmallSimplicialCategory.{u}} {x y : M}
    (f : 𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] y)) : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj M :=
  SSet.yonedaEquiv.symm (SimplicialThickening.ofFunctor (intervalOrdinaryFunctor f))

set_option backward.isDefEq.respectTransparency false in
private theorem nerveEdgeOfHom_start {M : SmallSimplicialCategory.{u}} {x y : M}
    (f : 𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] y)) : nerveEdgeObject (nerveEdgeOfHom f) 0 = x := by
  unfold nerveEdgeObject nerveEdgeOfHom
  rw [Equiv.apply_symm_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem nerveEdgeOfHom_end {M : SmallSimplicialCategory.{u}} {x y : M}
    (f : 𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] y)) : nerveEdgeObject (nerveEdgeOfHom f) 1 = y := by
  unfold nerveEdgeObject nerveEdgeOfHom
  rw [Equiv.apply_symm_apply]
  rfl

private def nerveEdgeHom {M : SmallSimplicialCategory.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj M) :
    𝟙_ SSet.{u} ⟶ (nerveEdgeObject f 0 ⟶[SSet.{u}] nerveEdgeObject f 1) :=
  intervalForwardPoint ≫ (SSet.yonedaEquiv f).map (thickIntervalPoint 0) (thickIntervalPoint 1)

set_option backward.isDefEq.respectTransparency false in
private theorem nerveEdgeHom_nerveEdgeOfHom {M : SmallSimplicialCategory.{u}} {x y : M}
    (f : 𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] y)) :
    nerveEdgeHom (nerveEdgeOfHom f) ≫
      eqToHom (congrArg₂ (fun a b : M ↦ a ⟶[SSet.{u}] b)
        (nerveEdgeOfHom_start f) (nerveEdgeOfHom_end f)) = f := by
  let E : (simplicialNerveFunctor.obj M) _⦋1⦌ :=
    SimplicialThickening.ofFunctor (intervalOrdinaryFunctor f)
  have comp (F : (simplicialNerveFunctor.obj M) _⦋1⦌) (h : F = E)
      (hx : F.obj (thickIntervalPoint 0) = x) (hy : F.obj (thickIntervalPoint 1) = y) :
      intervalForwardPoint ≫ F.map (thickIntervalPoint 0) (thickIntervalPoint 1) ≫
        eqToHom (congrArg₂ (fun a b : M ↦ a ⟶[SSet.{u}] b) hx hy) = f := by
    subst F
    change intervalForwardPoint ≫ (SimplicialThickening.ofFunctor (intervalOrdinaryFunctor f)).map
      (thickIntervalPoint 0) (thickIntervalPoint 1) ≫ eqToHom _ = f
    have h₀ : (thickIntervalPoint.{u} 0 : cosimplicialThickening.{u}.obj ⦋1⦌).as ≤
        (thickIntervalPoint.{u} 1 : cosimplicialThickening.{u}.obj ⦋1⦌).as := by decide
    rw [SimplicialThickening.ofFunctor_map_eq _ h₀, ← Category.assoc]
    have ht : intervalForwardPoint.{u} ≫ SemiCartesianMonoidalCategory.toUnit _ = 𝟙 _ :=
      isTerminalTensorUnit.hom_ext _ _
    rw [← Category.assoc, ht, Category.id_comp]
    rfl
  rw [nerveEdgeHom, Category.assoc]
  exact comp (SSet.yonedaEquiv (nerveEdgeOfHom f)) (Equiv.apply_symm_apply _ _)
    (nerveEdgeOfHom_start f) (nerveEdgeOfHom_end f)

private def nerveCounitHom {M : SmallSimplicialCategory.{u}} (x y : ((N).obj M) _⦋0⦌) :
    realizedHom (R) (v) x y ⟶
      (coherentNerveVertexEquiv M x ⟶[SSet.{u}] coherentNerveVertexEquiv M y) :=
  homMap (coherentRealizationAdjunction.counit.app M)
    (coherentNerveVertexEquiv_apply x).symm (coherentNerveVertexEquiv_apply y).symm

private theorem isIso_map_nerveCounitHom {M : SmallSimplicialCategory.{u}} [((N).obj M).Quasicategory]
    (hM : ∀ x y : M, (x ⟶[SSet.{u}] y).KanComplex) (x y : ((N).obj M) _⦋0⦌) :
    IsIso ((L).map (nerveCounitHom x y)) := by
  have := hM (coherentNerveVertexEquiv M x) (coherentNerveVertexEquiv M y)
  have hcmp : IsIso ((L).map (coherentNerveRightMappingComposite x y)) :=
    Localization.inverts (L) simplicialGeometricWeakEquivalences _
      (coherentNerveRightMappingComposite_geometricWeakEquivalence x y)
  have hsrc : IsIso ((L).map (rightMappingComparison x y)) :=
    Localization.inverts (L) simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_rightMappingComparison x y)
  have hh : IsIso ((L).map (rightMappingComparison x y) ≫ (L).map (nerveCounitHom x y)) := by
    rw [← Functor.map_comp, nerveCounitHom, ← coherentNerveRightMappingComposite_eq_homMap]
    exact hcmp
  exact IsIso.of_isIso_comp_left ((L).map (rightMappingComparison x y)) _

set_option backward.isDefEq.respectTransparency false in
private theorem nerveEdge_mate {M : SmallSimplicialCategory.{u}} (f : (Δ[1] : SSet.{u}) ⟶ (N).obj M) :
    (coherentRealizationStdSimplexIso.inv.app ⦋1⦌) ≫ (R).map f ≫
      coherentRealizationAdjunction.counit.app M = SSet.yonedaEquiv f := by
  let A := (N).obj M
  let adj := coherentRealizationAdjunction.{u}
  have he : adj.homEquiv A M (adj.counit.app M) = 𝟙 A :=
    (congrArg (adj.homEquiv A M) (adj.homEquiv_symm_id M)).symm.trans
      (Equiv.apply_symm_apply _ _)
  have h := coherentRealizationAdjunction_generator (adj.counit.app M) f
  change (adj.homEquiv A M (adj.counit.app M)).app (op ⦋1⦌) (SSet.yonedaEquiv f) = _ at h
  rw [he] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
private theorem nerveEdge_counitImage {M : SmallSimplicialCategory.{u}} (f : (Δ[1] : SSet.{u}) ⟶ (N).obj M) :
    let x := f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
    let y := f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
    SimplicialMap.homotopyEnrichmentEdge f ≫ (L).map (nerveCounitHom x y) =
      ε L ≫ (L).map (nerveEdgeHom f ≫
        eqToHom (congrArg₂ (fun a b : M ↦ a ⟶[SSet.{u}] b)
          (nerveEdgeObject_vertex f 0).symm (nerveEdgeObject_vertex f 1).symm)) := by
  let i₀ := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
  let i₁ := stdSimplex.obj₀Equiv.symm (1 : Fin 2)
  let x := f.app (op ⦋0⦌) i₀
  let y := f.app (op ⦋0⦌) i₁
  let j := coherentRealizationStdSimplexIso.{u}.app ⦋1⦌
  let c := coherentRealizationAdjunction.counit.app M
  let t (i : Fin 2) := vertex (R) (v) (stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u}) _⦋0⦌)
  have hj (i : Fin 2) : j.hom.obj (t i) = thickIntervalPoint i := by
    exact congrArg (fun a : ULift.{u} (Fin 2) ↦ (⟨a⟩ : SimplicialThickening (ULift.{u} (Fin 2))))
      (coherentRealizationStdSimplexIso_obj_vertex i)
  have hj' (i : Fin 2) : j.inv.obj (thickIntervalPoint i) = t i :=
    (congrArg j.inv.obj (hj i).symm).trans (congrArg (fun F ↦ F.obj (t i)) j.hom_inv_id)
  let k := homMap j.inv (hj' 0) (hj' 1)
  let a := realizedHomMap (R) (v) f (x := i₀) (y := i₁) (s := x) (t := y) rfl rfl
  have hcomp : k ≫ a ≫ nerveCounitHom x y =
      (SSet.yonedaEquiv f).map (thickIntervalPoint 0) (thickIntervalPoint 1) ≫
        eqToHom (congrArg₂ (fun a b : M ↦ a ⟶[SSet.{u}] b)
          (nerveEdgeObject_vertex f 0).symm (nerveEdgeObject_vertex f 1).symm) := by
    have h₀ : (j.inv ≫ (R).map f).obj (thickIntervalPoint 0) = vertex (R) (v) x :=
      (congrArg ((R).map f).obj (hj' 0)).trans (vertex_map (R) (v) f i₀)
    have h₁ : (j.inv ≫ (R).map f).obj (thickIntervalPoint 1) = vertex (R) (v) y :=
      (congrArg ((R).map f).obj (hj' 1)).trans (vertex_map (R) (v) f i₁)
    change homMap j.inv (hj' 0) (hj' 1) ≫
      homMap ((R).map f) (vertex_map (R) (v) f i₀) (vertex_map (R) (v) f i₁) ≫
      homMap c (coherentNerveVertexEquiv_apply x).symm (coherentNerveVertexEquiv_apply y).symm = _
    rw [← Category.assoc, homMap_comp rfl (hj' 0) (hj' 1)
      (vertex_map (R) (v) f i₀) (vertex_map (R) (v) f i₁) h₀ h₁]
    have he : (EnrichedFunctor.comp SSet.{u} j.inv ((R).map f)).comp SSet.{u} c = SSet.yonedaEquiv f :=
      (Category.assoc _ _ _).trans (nerveEdge_mate f)
    rw [homMap_comp he h₀ h₁ (coherentNerveVertexEquiv_apply x).symm
      (coherentNerveVertexEquiv_apply y).symm (nerveEdgeObject_vertex f 0).symm
      (nerveEdgeObject_vertex f 1).symm]
    rfl
  dsimp only
  rw [SimplicialMap.homotopyEnrichmentEdge_eq f (ε L ≫ (L).map (intervalForwardPoint ≫ k))]
  change ((ε L ≫ (L).map (intervalForwardPoint ≫ k)) ≫ (L).map a) ≫
    (L).map (nerveCounitHom x y) = _
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, Category.assoc,
    hcomp, ← Category.assoc]
  rfl

private def nervePostcompose {M : SmallSimplicialCategory.{u}}
    (x : ((N).obj M) _⦋0⦌) {y z : ((N).obj M) _⦋0⦌}
    (g : 𝟙_ H ⟶ (vtx ((N).obj M) y ⟶[H] vtx ((N).obj M) z)) :
    (vtx ((N).obj M) x ⟶[H] vtx ((N).obj M) y) ⟶
      (vtx ((N).obj M) x ⟶[H] vtx ((N).obj M) z) :=
  eHomWhiskerLeft H (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment ((N).obj M))
    (vtx ((N).obj M) x)) (ForgetEnrichment.homOf H (C := SimplicialMap.homotopyEnrichment ((N).obj M))
      (X := vtx ((N).obj M) y) (Y := vtx ((N).obj M) z) g)

set_option backward.isDefEq.respectTransparency false in
private theorem nerveCounitHom_map_postcompose {M : SmallSimplicialCategory.{u}}
    (x : ((N).obj M) _⦋0⦌) {y z : ((N).obj M) _⦋0⦌}
    (g : 𝟙_ H ⟶ (vtx ((N).obj M) y ⟶[H] vtx ((N).obj M) z)) :
    nervePostcompose x g ≫ (L).map (nerveCounitHom x z) =
      (L).map (nerveCounitHom x y) ≫
        eHomWhiskerLeft H
          (ForgetEnrichment.of H (C := simplicialGeometricHomotopyEnrichment M) (coherentNerveVertexEquiv M x))
          (ForgetEnrichment.homOf H (C := simplicialGeometricHomotopyEnrichment M)
            (X := coherentNerveVertexEquiv M y) (Y := coherentNerveVertexEquiv M z)
            (g ≫ (L).map (nerveCounitHom y z))) := by
  let F := simplicialGeometricHomotopyFunctor (coherentRealizationAdjunction.counit.app M)
  have hx (a : ((N).obj M) _⦋0⦌) :
      F.obj (vtx ((N).obj M) a) =
        (show simplicialGeometricHomotopyEnrichment M from coherentNerveVertexEquiv M a) :=
    (coherentNerveVertexEquiv_apply a).symm
  have norm (a b : ((N).obj M) _⦋0⦌) :
      (L).map (nerveCounitHom a b) = normalizedHMap F (hx a) (hx b) := by
    unfold nerveCounitHom homMap normalizedHMap
    rw [Functor.map_comp, eqToHom_map]
    rfl
  rw [nervePostcompose, norm x z, norm x y, norm y z]
  exact normalizedHMap_post F (hx x) (hx y) (hx z) g

private abbrev nerveEdgeSource {M : SmallSimplicialCategory.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ (N).obj M) := f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)

private abbrev nerveEdgeTarget {M : SmallSimplicialCategory.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ (N).obj M) := f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)

private def markedNerveEdgeHom {M : SmallSimplicialCategory.{u}} (f : (Δ[1] : SSet.{u}) ⟶ (N).obj M) :
    𝟙_ SSet.{u} ⟶
      (coherentNerveVertexEquiv M (nerveEdgeSource f) ⟶[SSet.{u}]
        coherentNerveVertexEquiv M (nerveEdgeTarget f)) :=
  nerveEdgeHom f ≫ eqToHom (congrArg₂ (fun a b : M ↦ a ⟶[SSet.{u}] b)
    (nerveEdgeObject_vertex f 0).symm (nerveEdgeObject_vertex f 1).symm)

set_option backward.isDefEq.respectTransparency false in
private theorem nerveCounitHom_postcompose_edge {M : SmallSimplicialCategory.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ (N).obj M) (x : ((N).obj M) _⦋0⦌) :
    nervePostcompose x (SimplicialMap.homotopyEnrichmentEdge f) ≫
        (L).map (nerveCounitHom x (nerveEdgeTarget f)) =
      (L).map (nerveCounitHom x (nerveEdgeSource f)) ≫
        (L).map (simplicialCorrespondencePostcompose (coherentNerveVertexEquiv M x) (markedNerveEdgeHom f)) := by
  rw [nerveCounitHom_map_postcompose, nerveEdge_counitImage, map_simplicialCorrespondencePostcompose]
  rfl

private def typedNerveEdge {M : SmallSimplicialCategory.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ (N).obj M) : Edge (nerveEdgeSource f) (nerveEdgeTarget f) :=
  Edge.mk (SSet.yonedaEquiv f)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const,
        SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const,
        SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const])

private theorem typedNerveEdge_enrichment {M : SmallSimplicialCategory.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ (N).obj M) :
    homotopyEnrichmentEdge (typedNerveEdge f) = SimplicialMap.homotopyEnrichmentEdge f := by
  have aux (g : (Δ[1] : SSet.{u}) ⟶ (N).obj M) (h : g = f)
      (hx : nerveEdgeSource g = nerveEdgeSource f) (hy : nerveEdgeTarget g = nerveEdgeTarget f) :
      hEdgePoint g hx hy = SimplicialMap.homotopyEnrichmentEdge f := by
    subst g
    rfl
  exact aux (SSet.yonedaEquiv.symm (typedNerveEdge f).edge) (Equiv.symm_apply_apply _ _) _ _

open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse toKanHomotopyCategory
  rightMappingSpacePostcompose isIso_toKanHomotopyCategory_map_iff_of_kan)

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_nervePostcompose_iff_nativePostcompose {M : SmallSimplicialCategory.{u}}
    [((N).obj M).Quasicategory] (hM : ∀ x y : M, (x ⟶[SSet.{u}] y).KanComplex)
    (f : (Δ[1] : SSet.{u}) ⟶ (N).obj M) (x : ((N).obj M) _⦋0⦌) :
    IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose x (typedNerveEdge f))) ↔
      HasSimplicialHomotopyInverse
        (simplicialCorrespondencePostcompose (coherentNerveVertexEquiv M x) (markedNerveEdgeHom f)) := by
  let y := nerveEdgeSource f
  let z := nerveEdgeTarget f
  let w := rightMappingSpacePostcompose x (typedNerveEdge f)
  have hY : (LeanFormalizations.Quasicategories.rightMappingSpace x (nerveEdgeSource f)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x (nerveEdgeSource f)
  have hZ : (LeanFormalizations.Quasicategories.rightMappingSpace x (nerveEdgeTarget f)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x (nerveEdgeTarget f)
  have hcy := isIso_rightMappingSpaceHomotopyComparison x y
  have hcz := isIso_rightMappingSpaceHomotopyComparison x z
  have h₁ : IsIso (toKanHomotopyCategory.map w) ↔
      IsIso ((L).map (rightMappingRealization.map w)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan w).trans
      ((isIso_mainH_map_iff w).symm.trans (isIso_hLocalized_rightMappingRealization_iff w).symm)
  have hw := rightMappingSpaceHomotopyComparison_postcompose x (typedNerveEdge f)
  rw [typedNerveEdge_enrichment] at hw
  change (L).map (rightMappingRealization.map w) ≫ rightMappingSpaceHomotopyComparison x z =
    rightMappingSpaceHomotopyComparison x y ≫ nervePostcompose x (SimplicialMap.homotopyEnrichmentEdge f) at hw
  have hc₀ := isIso_map_nerveCounitHom hM x y
  have hc₁ := isIso_map_nerveCounitHom hM x z
  have := hM (coherentNerveVertexEquiv M x) (coherentNerveVertexEquiv M y)
  have := hM (coherentNerveVertexEquiv M x) (coherentNerveVertexEquiv M z)
  rw [h₁, ← isIso_comp_right_iff _ (rightMappingSpaceHomotopyComparison x z), hw,
    isIso_comp_left_iff, ← isIso_comp_right_iff _ ((L).map (nerveCounitHom x z)),
    nerveCounitHom_postcompose_edge, isIso_comp_left_iff]
  exact isIso_mainH_map_iff _

private theorem projection_vertex_iff {M : SmallSimplicialCategory.{u}}
    (p : M ⟶ discreteSimplicialInterval.{u}) (x : ((N).obj M) _⦋0⦌) (i : Fin 2) :
    (simplicialCorrespondenceProjection p).app (op ⦋0⦌) x = stdSimplex.obj₀Equiv.symm i ↔
      discreteSimplicialIntervalEndpoint (p.obj (coherentNerveVertexEquiv M x)) = i := by
  rw [simplicialCorrespondenceProjection_vertex]
  exact stdSimplex.obj₀Equiv.symm.injective.eq_iff

set_option backward.isDefEq.respectTransparency false in
private theorem isCartesianEdge_iff_nativePostcompose {M : SmallSimplicialCategory.{u}}
    (p : M ⟶ discreteSimplicialInterval.{u}) (hM : ∀ x y : M, (x ⟶[SSet.{u}] y).KanComplex)
    (f : (Δ[1] : SSet.{u}) ⟶ (N).obj M) (hf : f ≫ simplicialCorrespondenceProjection p = 𝟙 _) :
    IsCartesianEdge (simplicialCorrespondenceProjection p) f ↔
      ∀ a : M, discreteSimplicialIntervalEndpoint (p.obj a) = 0 →
        HasSimplicialHomotopyInverse (simplicialCorrespondencePostcompose a (markedNerveEdgeHom f)) := by
  let q := simplicialCorrespondenceProjection p
  let : InnerFibration q := simplicialCorrespondenceProjection_innerFibration p hM
  let : ((N).obj M).Quasicategory := quasicategory_of_innerFibration q
  let E := coherentNerveVertexEquiv M
  let e := typedNerveEdge f
  have he : SSet.yonedaEquiv.symm e.edge = f := Equiv.symm_apply_apply _ _
  have h := isPCartesianEdge_iff_isIso_rightMappingSpacePostcompose q e
    ((congrArg (· ≫ q) he).trans hf)
  rw [he] at h
  refine h.trans ⟨?_, ?_⟩
  · intro h a ha
    let x := E.symm a
    have hA : E x = a := E.apply_symm_apply a
    have hx : q.app (op ⦋0⦌) x = stdSimplex.obj₀Equiv.symm 0 :=
      (projection_vertex_iff p x 0).2 (by rwa [hA])
    have hc := (isIso_nervePostcompose_iff_nativePostcompose hM f x).1 (h x hx)
    rwa [hA] at hc
  · intro h x hx
    exact (isIso_nervePostcompose_iff_nativePostcompose hM f x).2
      (h (E x) ((projection_vertex_iff p x 0).1 hx))

set_option backward.isDefEq.respectTransparency false in
private theorem nerveEdgeOfHom_projects_to_forward {M : SmallSimplicialCategory.{u}}
    (p : M ⟶ discreteSimplicialInterval.{u}) {x y : M}
    (hx : discreteSimplicialIntervalEndpoint (p.obj x) = 0)
    (hy : discreteSimplicialIntervalEndpoint (p.obj y) = 1)
    (u : 𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] y)) :
    nerveEdgeOfHom u ≫ simplicialCorrespondenceProjection p = 𝟙 _ := by
  let f := nerveEdgeOfHom u
  let q := simplicialCorrespondenceProjection p
  have h0 : q.app (op ⦋0⦌) (nerveEdgeSource f) = stdSimplex.obj₀Equiv.symm 0 :=
    (projection_vertex_iff p (nerveEdgeSource f) 0).2
      (by rwa [nerveEdgeSource, nerveEdgeObject_vertex f 0, nerveEdgeOfHom_start u])
  have h1 : q.app (op ⦋0⦌) (nerveEdgeTarget f) = stdSimplex.obj₀Equiv.symm 1 :=
    (projection_vertex_iff p (nerveEdgeTarget f) 1).2
      (by rwa [nerveEdgeTarget, nerveEdgeObject_vertex f 1, nerveEdgeOfHom_end u])
  change f ≫ q = 𝟙 _
  rcases baseEdge_eq_id_or_const (f ≫ q) with h | ⟨i, h⟩
  · exact h
  · have hconst (j : Fin 2) :
        (f ≫ q).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) = stdSimplex.obj₀Equiv.symm i := by
      rw [h, SSet.const_app, SimplexCategory.const_eq_id, op_id]
      change ((Δ[1] : SSet.{u}).map (𝟙 (op ⦋0⦌))) _ = _
      simp
    have hi := ((hconst 0).symm.trans h0).symm.trans ((hconst 1).symm.trans h1)
    exact False.elim ((by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective hi))

private theorem hasInverse_postcompose_transport {M : SmallSimplicialCategory.{u}}
    (a : M) {x y x' y' : M} (hx : x = x') (hy : y = y')
    {g : 𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] y)} {g' : 𝟙_ SSet.{u} ⟶ (x' ⟶[SSet.{u}] y')}
    (hg : g ≫ eqToHom (congrArg₂ (fun b c : M ↦ b ⟶[SSet.{u}] c) hx hy) = g') :
    HasSimplicialHomotopyInverse (simplicialCorrespondencePostcompose a g) ↔
      HasSimplicialHomotopyInverse (simplicialCorrespondencePostcompose a g') := by
  subst x' y'
  rw [eqToHom_refl, Category.comp_id] at hg
  rw [hg]

private theorem markedNerveEdgeHom_nerveEdgeOfHom {M : SmallSimplicialCategory.{u}} {x y : M}
    (u : 𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] y)) :
    markedNerveEdgeHom (nerveEdgeOfHom u) ≫
      eqToHom (congrArg₂ (fun a b : M ↦ a ⟶[SSet.{u}] b)
        ((nerveEdgeObject_vertex (nerveEdgeOfHom u) 0).trans (nerveEdgeOfHom_start u))
        ((nerveEdgeObject_vertex (nerveEdgeOfHom u) 1).trans (nerveEdgeOfHom_end u))) = u := by
  unfold markedNerveEdgeHom
  rw [Category.assoc, eqToHom_trans]
  change nerveEdgeHom (nerveEdgeOfHom u) ≫ eqToHom _ = u
  exact nerveEdgeHom_nerveEdgeOfHom u

/-- HTT Proposition 5.2.4.4. The coherent nerve of a fibrant simplicial
correspondence is Cartesian exactly when every original target object is
represented by postcomposition with an arrow from the initial fiber. -/
theorem isCartesianFibration_simplicialCorrespondenceProjection_iff
    {M : SmallSimplicialCategory.{u}} (p : M ⟶ discreteSimplicialInterval.{u})
    (hM : ∀ x y : M, (x ⟶[SSet.{u}] y).KanComplex) :
    IsCartesianFibration (simplicialCorrespondenceProjection p) ↔
      ∀ y : M, discreteSimplicialIntervalEndpoint (p.obj y) = 1 →
        ∃ x : M, discreteSimplicialIntervalEndpoint (p.obj x) = 0 ∧
          ∃ u : 𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] y),
            ∀ a : M, discreteSimplicialIntervalEndpoint (p.obj a) = 0 →
              HasSimplicialHomotopyInverse (simplicialCorrespondencePostcompose a u) := by
  let q := simplicialCorrespondenceProjection p
  let : InnerFibration q := simplicialCorrespondenceProjection_innerFibration p hM
  let E := coherentNerveVertexEquiv M
  change IsCartesianFibration q ↔ _
  rw [isCartesianFibration_iff_exists_forward_cartesianEdge q]
  constructor
  · intro h y hy
    let yv := E.symm y
    have hq : q.app (op ⦋0⦌) yv = stdSimplex.obj₀Equiv.symm 1 := by
      apply (projection_vertex_iff p yv 1).2
      change discreteSimplicialIntervalEndpoint (p.obj (E yv)) = 1
      rwa [show E yv = y from E.apply_symm_apply y]
    have hbase : (SSet.const yv : (Δ[0] : SSet.{u}) ⟶ (N).obj M) ≫ q =
        stdSimplex.δ (0 : Fin 2) := by rw [SSet.const_comp, hq, stdSimplex.δ_zero_eq_const]
    obtain ⟨d, hd⟩ := targetFiberVertex_lift q (SSet.const yv) hbase
    obtain ⟨f, hf, ht, hfCart⟩ := h d
    have hsource : q.app (op ⦋0⦌) (nerveEdgeSource f) = stdSimplex.obj₀Equiv.symm 0 :=
      congrArg (fun g : (Δ[1] : SSet.{u}) ⟶ Δ[1] ↦ g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hf
    have htarget : E (nerveEdgeTarget f) = y := by
      rw [nerveEdgeTarget, ht, hd, SSet.yonedaEquiv_const]
      exact E.apply_symm_apply y
    let u := markedNerveEdgeHom f ≫ eqToHom
      (congrArg (fun a : M ↦ E (nerveEdgeSource f) ⟶[SSet.{u}] a) htarget)
    refine ⟨E (nerveEdgeSource f), (projection_vertex_iff p _ 0).1 hsource, u, ?_⟩
    intro a ha
    exact (hasInverse_postcompose_transport a rfl htarget rfl).1
      ((isCartesianEdge_iff_nativePostcompose p hM f hf).1 hfCart a ha)
  · intro h d
    let y := (correspondenceTargetInclusion q).app (op ⦋0⦌) d
    have hqy : q.app (op ⦋0⦌) y = stdSimplex.obj₀Equiv.symm 1 := by
      change ((correspondenceTargetInclusion q) ≫ q).app (op ⦋0⦌) d = _
      rw [fiberInclusion_base q (0 : Fin 2), SSet.const_app,
        SimplexCategory.const_eq_id, op_id]
      change ((Δ[1] : SSet.{u}).map (𝟙 (op ⦋0⦌))) _ = _
      simp
    obtain ⟨x, hx, u, hu⟩ := h (E y) ((projection_vertex_iff p y 1).1 hqy)
    let f := nerveEdgeOfHom u
    have hf := nerveEdgeOfHom_projects_to_forward p hx ((projection_vertex_iff p y 1).1 hqy) u
    have ht : nerveEdgeTarget f = y := E.injective
      ((nerveEdgeObject_vertex f 1).trans (nerveEdgeOfHom_end u))
    refine ⟨f, hf, ht, (isCartesianEdge_iff_nativePostcompose p hM f hf).2 ?_⟩
    intro a ha
    exact (hasInverse_postcompose_transport a
      ((nerveEdgeObject_vertex f 0).trans (nerveEdgeOfHom_start u))
      ((nerveEdgeObject_vertex f 1).trans (nerveEdgeOfHom_end u))
      (markedNerveEdgeHom_nerveEdgeOfHom u)).2 (hu a ha)

end

end HigherToposTheory
