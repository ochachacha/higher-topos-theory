module

public import HigherToposTheory.Chapter7.WielandOuterSieveCounitLimit
public import HigherToposTheory.Chapter7.WielandOriginalSpaceSheafEquivalence

import all HigherToposTheory.Chapter7.WielandFiniteSheafRightExtensionUnit
import all HigherToposTheory.Chapter6.TopologicalLocalizations.PlusDiagonal
import all HigherToposTheory.Chapter6.SheafPlusUniversalProperty
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionKanEdges
import HigherToposTheory.Chapter6.LeftExactLocalizations.LimitComparisonTransport
public import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
import LeanFormalizations.Quasicategories.PrescribedEquivalenceExtension
import LeanFormalizations.Quasicategories.LeftMappingSpaceContractions
import all HigherToposTheory.Chapter5.LocallyCocartesianCriterion
public import HigherToposTheory.Chapter6.SheavesOnDisjointFamilies
import HigherToposTheory.Chapter6.TopologicalLocalizations.SieveLimitPresheaf
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-! # The native right-extension counit on the original total probes -/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.WielandProfiniteSite

open SieveFactorization (includeProbe liftedConeMap)
open SieveComponents (orbitRightExtension orbitRightExtension_pointwise orbitRestriction
  orbitRightExtensionCounit isIso_orbitRightExtensionCounit)
open SliceClassification (homEdge homotopyPrecomp)

noncomputable section

variable {p : ℕ} [Fact p.Prime]

set_option quotPrecheck false
local notation "orbitIndex[" p "]" =>
  (SSet.uliftFunctor.{1,0}).obj (nerve (WielandObj p)).op

/-- The original orbit diagram of the presheaf. -/
abbrev nativeOrbitDiagram (F : (presheaves (nerve (WielandObj p))) _⦋0⦌) :
    orbitIndex[p] ⟶ spaces.{0} :=
  presheaves.vertexEquiv _ F

/-- The original orbit diagram of the native finite-action extension,
restricted along the literal orbit inclusion. -/
abbrev nativeOrbitRoundTripDiagram (F : (presheaves (nerve (WielandObj p))) _⦋0⦌) :
    orbitIndex[p] ⟶ spaces.{0} :=
  nativeOrbitDiagram ((orbitRightExtension p ≫ orbitRestriction p).app (op ⦋0⦌) F)

set_option backward.isDefEq.respectTransparency false in
theorem nativeOrbitRoundTripDiagram_eq
    (F : (presheaves (nerve (WielandObj p))) _⦋0⦌) :
    nativeOrbitRoundTripDiagram F =
      (SSet.uliftFunctor.{1,0}).map (opFunctor.map (CategoryTheory.nerveMap (orbitInclusion p))) ≫
        presheaves.vertexEquiv (nerve (FiniteSite p)) ((orbitRightExtension p).app (op ⦋0⦌) F) :=
  CoveringSievePlus.restrict_vertex (CategoryTheory.nerveMap (orbitInclusion p)) _

set_option backward.isDefEq.respectTransparency false in
/-- On an original orbit sheaf the comparison uses the actual chosen
finite-action sheaf extension and subsequent restriction. -/
theorem nativeOrbitRoundTripDiagram_of_sheaf (F : (wielandInfinitySheaves p : SSet) _⦋0⦌) :
    nativeOrbitRoundTripDiagram F.val = nativeOrbitDiagram
      (((SieveComponents.chosenOrbitSheafRightExtension p ≫ SieveComponents.finiteSheafOrbitRestriction p).app
        (op ⦋0⦌) F).val) := by
  have h :
      (SieveComponents.chosenOrbitSheafRightExtension p ≫ SieveComponents.finiteSheafOrbitRestriction p) ≫
          (wielandInfinitySheaves p).ι =
        (wielandInfinitySheaves p).ι ≫ (orbitRightExtension p ≫ orbitRestriction p) := by
    rw [Category.assoc, SieveComponents.finiteSheafOrbitRestriction_ι,
      SieveComponents.chosenOrbitSheafRightExtension_ι_assoc]
  let evaluate (f : (wielandInfinitySheaves p : SSet) ⟶ presheaves (nerve (WielandObj p))) :=
    nativeOrbitDiagram (f.app (op ⦋0⦌) F)
  exact (congrArg evaluate h).symm

private theorem orbitDiagram_vertex (v : (presheaves (nerve (WielandObj p))) _⦋0⦌) :
    functionSpaceVertexEquiv (orbitIndex[p]) spaces.{0} (nativeOrbitDiagram v) = v := by
  change functionSpaceVertexEquiv (orbitIndex[p]) spaces.{0}
    (functorSimplicialSetVertexEquiv (orbitIndex[p]) spaces.{0} v) = v
  rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  exact Equiv.symm_apply_apply _ _

private abbrev nativeCounit (p : ℕ) [Fact p.Prime] :=
  orbitRightExtensionCounit (SieveComponents.orbitRightExtension_adjunction p)

private def nativeCounitFunctionEdge (F : (presheaves (nerve (WielandObj p))) _⦋0⦌) :
    Edge (functionSpaceVertexEquiv (orbitIndex[p]) spaces.{0} (nativeOrbitRoundTripDiagram F))
      (functionSpaceVertexEquiv (orbitIndex[p]) spaces.{0} (nativeOrbitDiagram F)) :=
  (homEdge (nativeCounit p) F).ofEq (orbitDiagram_vertex _).symm (orbitDiagram_vertex _).symm

set_option maxHeartbeats 700000 in
/-- The native right-extension counit at the supplied presheaf, viewed on
the original orbit index. -/
@[no_expose] def nativeOrbitCounitHomotopy
    (F : (presheaves (nerve (WielandObj p))) _⦋0⦌) :
    SSet.Homotopy (nativeOrbitRoundTripDiagram F) (nativeOrbitDiagram F) :=
  PlusDiagonalAux.edgeHomotopy (nativeCounitFunctionEdge F)

/-- Evaluating the native diagram homotopy recovers the original presheaf
counit's cylinder at the given orbit presheaf. -/
theorem nativeOrbitCounitHomotopy_cylinder
    (hAdj : IsQuasicategoryLeftAdjoint (orbitRestriction p) (orbitRightExtension p))
    (F : (presheaves (nerve (WielandObj p))) _⦋0⦌) :
    (nativeOrbitCounitHomotopy F).h =
      uncurry (SSet.yonedaEquiv.symm (homEdge (orbitRightExtensionCounit hAdj) F).edge) := by
  rw [show hAdj = SieveComponents.orbitRightExtension_adjunction p from Subsingleton.elim _ _]
  exact Eq.symm rfl

set_option backward.isDefEq.respectTransparency false in
theorem isIso_nativeOrbitCounitHomotopy_component
    (F : (presheaves (nerve (WielandObj p))) _⦋0⦌) (a : (orbitIndex[p]) _⦋0⦌) :
    IsIso (homMk (homEdge (nativeOrbitCounitHomotopy F) a)) := by
  let e := nativeCounitFunctionEdge F
  have he : IsIso (homMk e) := isIso_homMk_of_edge_eq _ _
    (show (homEdge (nativeCounit p) F).edge = e.edge from rfl)
    (isIso_orbitRightExtensionCounit (SieveComponents.orbitRightExtension_adjunction p)
      (orbitRightExtension_pointwise p) F)
  have h := CoveringSievePlus.evalFunctionEdge_isIso a e he
  rw [PlusDiagonalAux.evalFunctionEdge_eq] at h
  exact h

variable {X : FiniteSite p} (R : Sieve X)

local notation "probes[" r "]" =>
  (SSet.uliftFunctor.{1,0}).map (opFunctor.map (CategoryTheory.nerveMap (SieveFactorization.totalProj (orbitInclusion p) r)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The two original counits give a comparison on the total probes. Its
composite with the native counit reads back the outer counit at each probe. -/
theorem exists_orbitOuterNativeProbeComparison
    (F : (presheaves (nerve (WielandObj p))) _⦋0⦌)
    {E : (ihom _).obj spaces.{0} ⟶ (ihom _).obj spaces.{0}}
    (ε : SSet.Homotopy (E ≫ (MonoidalClosed.pre (orbitOuterIndexMap R)).app spaces.{0}) (𝟙 _)) :
    ∃ h : SSet.Homotopy
        (orbitOuterIndexMap R ≫ orbitOuterExtensionDiagram R (nativeOrbitDiagram F) E)
        (orbitFactorizationDiagram R (nativeOrbitRoundTripDiagram F)),
      ∀ a, homMk (homEdge h a) ≫ homMk (homEdge (homotopyPrecomp probes[R]
        (nativeOrbitCounitHomotopy F)) a) =
          homMk (homEdge (orbitOuterCounitHomotopy R (nativeOrbitDiagram F) ε) a) := by
  let n := homotopyPrecomp probes[R] (nativeOrbitCounitHomotopy F)
  let o := orbitOuterCounitHomotopy R (nativeOrbitDiagram F) ε
  have hn a : IsIso (homMk (homEdge n a)) := by
    rw [show homEdge n a = homEdge (nativeOrbitCounitHomotopy F)
      (probes[R].app (op ⦋0⦌) a) from SliceClassification.homEdge_homotopyPrecomp _ _ _]
    exact isIso_nativeOrbitCounitHomotopy_component _ _
  obtain ⟨invN, hInv⟩ := SliceClassification.exists_homotopy_inverse n hn
  obtain ⟨h, hcomp⟩ := SliceClassification.exists_homotopy_comp o invN
  refine ⟨h, fun a ↦ ?_⟩
  have := hn a
  have hInv' : homMk (homEdge invN a) ≫ homMk (homEdge n a) = 𝟙 _ := by
    apply (cancel_epi (homMk (homEdge n a))).1
    rw [← Category.assoc, hInv a, Category.id_comp, Category.comp_id]
  rw [← hcomp a, Category.assoc, hInv', Category.comp_id]

local notation "U₁" => SSet.uliftFunctor.{1,0}
local notation "I" => orbitInclusion p
local notation "D" => spaces.{0}
local notation "A[" r "]" => (U₁).obj (nerve (SieveFactorization.Total I r)).op
local notation "B[" r "]" => (U₁).obj (nerve (r).arrows.category).op
local notation "N[" f "]" => CategoryTheory.nerveMap f
local notation "liftOp[" f "]" => (U₁).map (opFunctor.map N[f])

private abbrev outerDomain (R : Sieve X) := SieveFactorization.outerProjection I R ⋙ R.arrows.diagram

/-- Evaluate the native finite-action extension on the domains of the
original outer sieve arrows. -/
abbrev nativeOuterDomainDiagram (F : (presheaves (nerve (WielandObj p))) _⦋0⦌) :
    B[R] ⟶ D :=
  liftOp[R.arrows.diagram] ≫
    presheaves.vertexEquiv (nerve (FiniteSite p)) ((orbitRightExtension p).app (op ⦋0⦌) F)

/-- The native diagram sends the opposite of an outer triangle to the
restriction along its actual domain arrow. -/
theorem nativeOuterDomainDiagram_edge
    (F : (presheaves (nerve (WielandObj p))) _⦋0⦌)
    {s t : R.arrows.category} (f : s ⟶ t) :
    ((SiteSheaves.uliftEdge (opEdge (nerve.edgeMk f))).map (nativeOuterDomainDiagram R F)).edge =
      ((SiteSheaves.uliftEdge (opEdge (nerve.edgeMk (R.arrows.diagram.map f)))).map
        (presheaves.vertexEquiv (nerve (FiniteSite p)) ((orbitRightExtension p).app (op ⦋0⦌) F))).edge := by
  let d := presheaves.vertexEquiv (nerve (FiniteSite p)) ((orbitRightExtension p).app (op ⦋0⦌) F)
  change d.app (op ⦋1⦌) (ULift.up (opObjEquiv.symm
    ((nerve.edgeMk f).map N[R.arrows.diagram]).edge)) =
    d.app (op ⦋1⦌) (ULift.up (opObjEquiv.symm (nerve.edgeMk (R.arrows.diagram.map f)).edge))
  have h : ((nerve.edgeMk f).map N[R.arrows.diagram]).edge =
      (nerve.edgeMk (R.arrows.diagram.map f)).edge := by
    congr 1
    apply nerve.homEquiv.injective
    exact (nerve.homEquiv_edgeMk_map_nerveMap f R.arrows.diagram).trans (nerve.homEquiv_edgeMk _).symm
  exact congrArg (fun k : (nerve (FiniteSite p)) _⦋1⦌ ↦
    d.app (op ⦋1⦌) (ULift.up (opObjEquiv.symm k))) h

private def factorizationLeg : SieveFactorization.totalProj I R ⋙ I ⟶ outerDomain R where
  app a := a.fiber.hom
  naturality _ _ m := CostructuredArrow.w m.fiber

set_option backward.isDefEq.respectTransparency false in
private theorem liftOp_comp {C J K : Type} [SmallCategory C] [SmallCategory J] [SmallCategory K]
    (f : C ⥤ J) (g : J ⥤ K) :
    liftOp[f ⋙ g] = liftOp[f] ≫ liftOp[g] := by
  rw [show N[f ⋙ g] = N[f] ≫ N[g] from rfl, Functor.map_comp, Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The native restriction to the inner probe follows the actual
factorization arrow at every object of the total category. -/
@[no_expose] def nativeFactorizationRestriction (F : (presheaves (nerve (WielandObj p))) _⦋0⦌) :
    SSet.Homotopy (orbitOuterIndexMap R ≫ nativeOuterDomainDiagram R F)
      (orbitFactorizationDiagram R (nativeOrbitRoundTripDiagram F)) := by
  let H := homotopyUnderOpposite (nerveNatTransHomotopy (factorizationLeg R))
  let d := presheaves.vertexEquiv (nerve (FiniteSite p)) ((orbitRightExtension p).app (op ⦋0⦌) F)
  refine LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder (uliftCylinder H.h ≫ d) ?_ ?_
  · rw [← Category.assoc, ι₀_uliftCylinder, H.h₀]
    change liftOp[outerDomain R] ≫ d = _
    rw [liftOp_comp, Category.assoc]
  · rw [← Category.assoc, ι₁_uliftCylinder, H.h₁]
    change liftOp[SieveFactorization.totalProj I R ⋙ I] ≫ d = probes[R] ≫ nativeOrbitRoundTripDiagram F
    rw [liftOp_comp, Category.assoc, nativeOrbitRoundTripDiagram_eq]

open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open CoveringSievePlus (homotopyFunctionEdge evalFunctionEdge_compStruct)

local notation "L[" r "]" => (MonoidalClosed.pre (orbitOuterIndexMap r)).app D

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem exists_outerCounitMate
    (F : orbitIndex[p] ⟶ D) (d : B[R] ⟶ D)
    {E : (ihom A[R]).obj D ⟶ (ihom B[R]).obj D}
    (θ : AdjunctionUnitTransformation (opFunctor.map E) (opFunctor.map L[R]))
    (hθ : letI : ((ihom A[R]).obj D).op.Quasicategory :=
      LeanFormalizations.Quasicategories.quasicategory_op; θ.IsUnit)
    (n : SSet.Homotopy (orbitOuterIndexMap R ≫ d) (orbitFactorizationDiagram R F)) :
    ∃ h : SSet.Homotopy d (orbitOuterExtensionDiagram R F E),
      ∀ a, homMk (homEdge (homotopyPrecomp (orbitOuterIndexMap R) h) a) ≫
        homMk (homEdge (orbitOuterCounitHomotopy R F θ.opCounit) a) = homMk (homEdge n a) := by
  let δ := orbitOuterIndexMap R
  let f := orbitFactorizationDiagram R F
  let g := orbitOuterExtensionDiagram R F E
  let v := functionSpaceVertexEquiv A[R] D f
  let w := functionSpaceVertexEquiv B[R] D d
  let ε := homEdge θ.opCounit v
  let en := (homotopyFunctionEdge n).ofEq (functionSpaceVertexEquiv_pre δ d).symm rfl
  let : ((ihom A[R]).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom B[R]).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom A[R]).obj D).op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : ((ihom B[R]).obj D).op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  obtain ⟨m, hm⟩ := (SliceClassification.bijective_opCounit θ hθ w v).2 (homMk en)
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom m
  have hm' : homMk (e.map L[R]) ≫ homMk ε = homMk en := by
    rw [← mapHomotopyCategory_map_homMk, he]
    exact hm
  obtain ⟨τ⟩ := compStruct_of_homMk_comp_eq hm'
  let h := PlusDiagonalAux.edgeHomotopy (e.ofEq rfl
    (Equiv.apply_symm_apply (functionSpaceVertexEquiv B[R] D) (E.app (op ⦋0⦌) v)).symm)
  let hδ := homotopyPrecomp δ h
  let o := orbitOuterCounitHomotopy R F θ.opCounit
  have h₀ : (e.map L[R]).edge = (homotopyFunctionEdge hδ).edge := by
    change _ = SSet.yonedaEquiv (curry ((δ ▷ (Δ[1] : SSet.{1})) ≫
      uncurry (SSet.yonedaEquiv.symm e.edge)))
    rw [← curry_pre_app, curry_uncurry, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have h₁ : ε.edge = (homotopyFunctionEdge o).edge := by
    symm
    change SSet.yonedaEquiv (curry o.h) = _
    rw [orbitOuterCounitHomotopy_cylinder, curry_uncurry, Equiv.apply_symm_apply]
  let τ' : Edge.CompStruct (homotopyFunctionEdge hδ) (homotopyFunctionEdge o)
      (homotopyFunctionEdge n) :=
    Edge.CompStruct.mk τ.simplex (τ.d₂.trans h₀) (τ.d₀.trans h₁) τ.d₁
  refine ⟨h, fun a ↦ ?_⟩
  have hh := HomotopyCategory.homMk_comp_homMk (evalFunctionEdge_compStruct a τ')
  rw [CoveringSievePlus.evalFunctionEdge_homotopy, CoveringSievePlus.evalFunctionEdge_homotopy,
    CoveringSievePlus.evalFunctionEdge_homotopy] at hh
  exact hh

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The comparison on outer arrows transposes the actual native restriction
along the factorization, followed by the native counit. -/
theorem exists_orbitOuterNativeDomainComparison
    (F : (presheaves (nerve (WielandObj p))) _⦋0⦌)
    {E : (ihom A[R]).obj D ⟶ (ihom B[R]).obj D}
    (θ : AdjunctionUnitTransformation (opFunctor.map E) (opFunctor.map L[R]))
    (hθ : letI : ((ihom A[R]).obj D).op.Quasicategory :=
      LeanFormalizations.Quasicategories.quasicategory_op; θ.IsUnit) :
    ∃ h : SSet.Homotopy (nativeOuterDomainDiagram R F)
        (orbitOuterExtensionDiagram R (nativeOrbitDiagram F) E),
      ∀ a, homMk (homEdge (homotopyPrecomp (orbitOuterIndexMap R) h) a) ≫
          homMk (homEdge (orbitOuterCounitHomotopy R (nativeOrbitDiagram F) θ.opCounit) a) =
        homMk (homEdge (nativeFactorizationRestriction R F) a) ≫
          homMk (homEdge (homotopyPrecomp probes[R] (nativeOrbitCounitHomotopy F)) a) := by
  obtain ⟨n, hn⟩ := SliceClassification.exists_homotopy_comp
    (nativeFactorizationRestriction R F) (homotopyPrecomp probes[R] (nativeOrbitCounitHomotopy F))
  obtain ⟨h, hh⟩ := exists_outerCounitMate R (nativeOrbitDiagram F) (nativeOuterDomainDiagram R F) θ hθ n
  exact ⟨h, fun a ↦ (hh a).trans (hn a).symm⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- At an outer arrow whose domain is an original orbit, the native
finite-action value and the outer right-extension value are isomorphic.
Both compare to the original probe at the identity of that orbit. -/
theorem nonempty_iso_nativeOuterDomain_at_orbit
    (F : (presheaves (nerve (WielandObj p))) _⦋0⦌)
    {E : (ihom A[R]).obj D ⟶ (ihom B[R]).obj D}
    (hE : CoveringSievePlus.IsPointwiseRightExtensionFunctor (orbitOuterIndexMap R) E)
    (a : WielandObj p) (f : (I).obj a ⟶ X) (hf : R f) :
    let s := R.arrows.categoryMk f hf
    Nonempty (HomotopyCategory.mk ((nativeOuterDomainDiagram R F).app (op ⦋0⦌) (orbitOuterVertex R s)) ≅
      HomotopyCategory.mk ((orbitOuterExtensionDiagram R (nativeOrbitDiagram F) E).app
        (op ⦋0⦌) (orbitOuterVertex R s))) := by
  intro s
  let K₀ := nerve (CostructuredArrow I ((I).obj a))
  let K := (U₁).obj K₀.op
  let idProbe : CostructuredArrow I ((I).obj a) := CostructuredArrow.mk (𝟙 ((I).obj a))
  let z : K _⦋0⦌ := ULift.up (opObjEquiv.symm (nerveVertex idProbe))
  have hFin : LeanFormalizations.Quasicategories.IsFinal K₀ (nerveVertex idProbe) :=
    (isFinal_nerve_iff_nonempty_isTerminal idProbe).2 ⟨CostructuredArrow.mkIdTerminal⟩
  have hInit : LeanFormalizations.Quasicategories.IsInitial K z :=
    (isInitial_ulift_iff.{0,1}).2 (LeanFormalizations.Quasicategories.isInitial_op_of_isFinal hFin)
  let : K.Quasicategory := (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2
    LeanFormalizations.Quasicategories.quasicategory_op
  obtain ⟨q, _, hp, _, hq, hb⟩ :=
    exists_orbitOuterPointwiseLimit R (nativeOrbitDiagram F) hE s
  let q' : simplicialLeftCone K ⟶ D := liftedConeMap (includeProbe I R s) ≫ q
  let e := limitConeLeg q' z
  have he : IsIso (homMk e) :=
    isIso_homMk_of_edge_eq _ e (limitConeLeg_edge _ _).symm (isIso_homMk_of_isLimitDiagram_initial hInit q' hq)
  have ha :
      limitConeApex q' = (orbitOuterExtensionDiagram R (nativeOrbitDiagram F) E).app
        (op ⦋0⦌) (orbitOuterVertex R s) := by
    change SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q') = _
    have h : simplicialLeftConePoint.app K ≫ q' = simplicialLeftConePoint.app _ ≫ q := by
      change simplicialLeftConePoint.app K ≫
        simplicialLeftConeFunctor.map liftOp[includeProbe I R s] ≫ q = _
      rw [← Category.assoc, ← simplicialLeftConePoint.naturality, Functor.const_obj_map]
      exact congrArg (· ≫ q) (Category.id_comp _)
    rw [h, hp, SSet.yonedaEquiv_const]
  let a₀ := OrdinaryPresheafDensity.siteVertex a
  have ht : (simplicialLeftConeDiagram.app K ≫ q').app (op ⦋0⦌) z =
      (nativeOrbitDiagram F).app (op ⦋0⦌) a₀ := by
    change (simplicialLeftConeDiagram.app _ ≫ liftedConeMap (includeProbe I R s) ≫ q).app (op ⦋0⦌) z = _
    rw [hb]
    rfl
  have hn : (nativeOuterDomainDiagram R F).app (op ⦋0⦌) (orbitOuterVertex R s) =
      (nativeOrbitRoundTripDiagram F).app (op ⦋0⦌) a₀ := by
    rw [nativeOrbitRoundTripDiagram_eq]
    let d := presheaves.vertexEquiv (nerve (FiniteSite p)) ((orbitRightExtension p).app (op ⦋0⦌) F)
    exact congrArg (fun k : (nerve (FiniteSite p)) _⦋0⦌ ↦
      d.app (op ⦋0⦌) (ULift.up (opObjEquiv.symm k))) (ComposableArrows.ext₀ rfl)
  have hi := isIso_nativeOrbitCounitHomotopy_component F a₀
  exact ⟨eqToIso (congrArg HomotopyCategory.mk hn) ≪≫
    asIso (homMk (homEdge (nativeOrbitCounitHomotopy F) a₀)) ≪≫
    (eqToIso (congrArg HomotopyCategory.mk ha.symm) ≪≫ asIso (homMk e) ≪≫
      eqToIso (congrArg HomotopyCategory.mk ht)).symm⟩

open EquivalenceCylinderBoundaryReduction (IsEquivalenceCylinder isEquivalenceCylinder_iff)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- Transport the actual counit cone to the native round-trip probe diagram
along the inverse of the original native counit. The resulting cylinder
compares the two limiting cones over the specified diagram equivalence. -/
theorem exists_orbitOuterCounitCone_nativeTransport
    (F : (presheaves (nerve (WielandObj p))) _⦋0⦌)
    {E : (ihom A[R]).obj D ⟶ (ihom B[R]).obj D}
    {ε : SSet.Homotopy (E ≫ L[R]) (𝟙 _)}
    {q : simplicialLeftCone B[R] ⟶ D}
    (c : OrbitOuterCounitCone R (nativeOrbitDiagram F) ε q) (hc : IsLimitDiagram c.target) :
    ∃ h : SSet.Homotopy (orbitFactorizationDiagram R (nativeOrbitDiagram F))
        (orbitFactorizationDiagram R (nativeOrbitRoundTripDiagram F)),
      (∀ a, homMk (homEdge (homotopyPrecomp probes[R] (nativeOrbitCounitHomotopy F)) a) ≫
        homMk (homEdge h a) = 𝟙 _) ∧
      ∃ H : simplicialLeftCone A[R] ⊗ (Δ[1] : SSet.{1}) ⟶ D,
        SSet.ι₀ ≫ H = c.target ∧
        (simplicialLeftConeDiagram.app A[R] ▷ (Δ[1] : SSet.{1})) ≫ H = h.h ∧
        IsEquivalenceCylinder H ∧ IsLimitDiagram (SSet.ι₁ ≫ H) ∧
        simplicialLeftConeDiagram.app A[R] ≫ SSet.ι₁ ≫ H =
          orbitFactorizationDiagram R (nativeOrbitRoundTripDiagram F) := by
  let n := homotopyPrecomp probes[R] (nativeOrbitCounitHomotopy F)
  have hn (a : A[R] _⦋0⦌) : IsIso (homMk (homEdge n a)) := by
    dsimp only [n]
    rw [SliceClassification.homEdge_homotopyPrecomp]
    exact isIso_nativeOrbitCounitHomotopy_component _ _
  obtain ⟨h, hh⟩ := SliceClassification.exists_homotopy_inverse n hn
  have hi : IsEquivalenceCylinder h.h := (isEquivalenceCylinder_iff h.h).2 fun a ↦ by
    have := hn a
    have hcomp : IsIso (homMk (homEdge n a) ≫ homMk (homEdge h a)) := by
      rw [hh a]
      infer_instance
    have hinv : IsIso (homMk (homEdge h a)) := IsIso.of_isIso_comp_left (homMk (homEdge n a))
      (homMk (homEdge h a))
    have he : (homEdge h a).edge = cylinderEdge h.h a := by
      apply SSet.yonedaEquiv.symm.injective
      rw [SliceClassification.homEdge_yoneda, cylinderEdge, Equiv.symm_apply_apply]
    exact isIso_homMk_of_edge_eq _ _ he hinv
  let i := simplicialLeftConeDiagram.app A[R]
  let : Mono i := LeanFormalizations.Quasicategories.mono_inr _ _
  obtain ⟨H, h₀, hB, hInv⟩ :=
    LeanFormalizations.Quasicategories.exists_equivalenceCylinder_extension_of_mono i c.target h.h
      (h.h₀.trans c.target_base.symm) ((isIso_homMk_iff_nonempty_invStruct _).1 hi)
  have hIso : IsEquivalenceCylinder H := (isIso_homMk_iff_nonempty_invStruct _).2 hInv
  refine ⟨h, hh, H, h₀, hB, hIso, (isLimitDiagram_iff_of_equivalenceCylinder H hIso).1
    (h₀.symm ▸ hc), ?_⟩
  rw [← SSet.ι₁_comp_assoc, hB, h.h₁]

end

end HigherToposTheory.WielandProfiniteSite
