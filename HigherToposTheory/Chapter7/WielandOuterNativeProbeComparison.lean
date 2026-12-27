module

public import HigherToposTheory.Chapter7.WielandOuterSieveCounitLimit
public import HigherToposTheory.Chapter7.WielandOriginalSpaceSheafEquivalence

import all HigherToposTheory.Chapter7.WielandFiniteSheafRightExtensionUnit
import all HigherToposTheory.Chapter6.TopologicalLocalizations.PlusDiagonal
import all HigherToposTheory.Chapter6.SheafPlusUniversalProperty

/-! # The native right-extension counit on the original total probes -/

@[expose] public section

open CategoryTheory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.WielandProfiniteSite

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

end

end HigherToposTheory.WielandProfiniteSite
