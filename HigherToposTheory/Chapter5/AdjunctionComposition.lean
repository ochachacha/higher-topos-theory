module
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction

import HigherToposTheory.Chapter3.MappingSimplexRelativeNerve
import HigherToposTheory.Chapter3.RelativeNerveCocartesian
import all HigherToposTheory.Chapter3.CartesianMappingSimplexApproximation
import all HigherToposTheory.Chapter3.CartesianMappingSimplexComparison
import HigherToposTheory.Chapter2.Bifibrations
import HigherToposTheory.Chapter3.CartesianCategoricalFibrations
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import HigherToposTheory.Chapter5.ConsecutiveCocartesianLifts
import HigherToposTheory.Chapter5.MappingSimplexAssociatedFunctors
import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import HigherToposTheory.Chapter5.CocartesianCylinderComposition
import HigherToposTheory.Chapter5.AssociatedIntervalComposition

/-!
# Staged composition of quasicategory adjunctions

This is the independently reviewed HTT Proposition 5.2.2.6 proof supplied by
Hub [#2780](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2780#issuecomment-7877954934).
Hub [#2783](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2783)
owns its integration.
-/

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory SSet HigherToposTheory
open HigherToposTheory.RelativeNerve HigherToposTheory.IntervalCorrespondence LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

set_option backward.isDefEq.respectTransparency false in
theorem prescribed_covariant_mapping_simplex_comparison {n : ℕ}
    (A : Fin (n + 1) ⥤ SSet.{u}) (hA : ∀ i, (A.obj i).Quasicategory) :
    IsCovariantMappingSimplexQuasiEquivalence A (relativeNerveOrdinalProjection A)
      (covariantMappingSimplexToRelativeNerve A) := by
  let F := relativeNerveOrdinalDiagram A
  have hF (a : ULift.{u} (Fin (n + 1))) : (F.obj a).Quasicategory := hA a.down
  refine ⟨?_, covariantMappingSimplexToRelativeNerve_projection A, ?_, fun i ↦ ?_⟩
  · exact cocartesianFibrations_comp _ _
      ((isCocartesianFibration_iff_shared _).1 (isCocartesianFibration_relativeNerveProjection hF))
      (cocartesianFibrations_of_isIso _)
  · intro e he
    have hm : IsEquivalenceInTarget (e ≫ covariantMappingSimplexToRelativeNerve A) :=
      nonempty_invStruct_of_isDegenerateEdge
        ((isDegenerateEdge_iff_mem_degenerate _).2 (covariantMappingSimplexToRelativeNerve_marked A e he))
    exact LeanFormalizations.Quasicategories.isCocartesianEdge_comp _ _ _
      ((isCocartesianEdge_iff_shared _ _).1 (isCocartesianEdge_of_isEquivalenceInTarget hF hm))
      (isCocartesianEdge_of_leftFibrations _ (MorphismProperty.rlp_of_isIso _ _) _)
  · rw [covariantMappingSimplexToRelativeNerve_fiberComparison]
    exact categoricalEquivalences.of_isIso _

set_option backward.isDefEq.respectTransparency false in
theorem exists_prescribed_cartesian_mapping_simplex_comparison {n : ℕ}
    (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) (hD : ∀ i, (D.obj i).Quasicategory) :
    ∃ (X : SSet.{u}) (p : X ⟶ Δ[n]) (q : cartesianMappingSimplex D ⟶ X),
      IsCartesianMappingSimplexQuasiEquivalence D p q := by
  let A := cartesianMappingSimplexCovariantDiagram D
  let Y := relativeNerve (relativeNerveOrdinalDiagram A)
  let qC := covariantMappingSimplexToRelativeNerve A
  let pC := relativeNerveOrdinalProjection A
  have hA (i : Fin (n + 1)) : (A.obj i).Quasicategory := by
    let : (D.obj (op i.rev)).Quasicategory := hD _
    exact HigherToposTheory.quasicategory_op
  have hC := prescribed_covariant_mapping_simplex_comparison A hA
  let p := cartesianMappingSimplexOppositeBaseMap pC
  let E := cartesianMappingSimplexOppositeIso D
  let q := E.hom ≫ opFunctor.map qC
  have hCart : IsCartesianFibration p :=
    isCartesianFibration_comp ((isCocartesianFibration_iff_shared _).2 hC.cocartesian)
      (isCartesianFibration_of_isIso (stdSimplex.opIso ⦋n⦌).hom)
  have hBase : q ≫ p = cartesianMappingSimplexProjection D := by
    change (E.hom ≫ opFunctor.map qC) ≫ opFunctor.map pC ≫ (stdSimplex.opIso ⦋n⦌).hom = _
    rw [Category.assoc, ← Functor.map_comp_assoc, hC.overBase]
    exact cartesianMappingSimplexOppositeIso_projection D
  refine ⟨Y.op, p, q, ⟨(isCartesianFibration_iff_shared _).1 hCart, hBase, ?_, ?_⟩⟩
  · intro e he
    let e' := MarkedSSet.unopEdge (e ≫ E.hom)
    have he' : e' ∈ covariantMappingSimplexMarkedEdges A :=
      (cartesianMappingSimplexOppositeIso_mem_marked_iff D e).2 he
    have hc' := (isCocartesianEdge_iff_shared _ _).2 (hC.carriesMarked e' he')
    change IsCartesianEdge (opFunctor.map pC) (opEdgeMap (e' ≫ qC)) at hc'
    have hEdge : opEdgeMap e' = e ≫ E.hom := opEdgeMap_unopEdge _
    rw [opEdgeMap_comp, hEdge, Category.assoc] at hc'
    exact isCartesianEdge_comp _ _ _ hc' (isCartesianEdge_of_isIso _ _)
  · let b := SSet.opFunctorCompOpFunctorIso.app Y
    let p' := cartesianMappingSimplexOppositeBaseMap p
    let q' := cartesianMappingSimplexOppositeComparison D q
    have hb : b.hom ≫ pC = p' := by
      change b.hom ≫ pC = opFunctor.map (opFunctor.map pC ≫ (stdSimplex.opIso ⦋n⦌).hom) ≫ _
      rw [Functor.map_comp, Category.assoc, oppositeStandardSimplex_involutive]
      exact (SSet.opFunctorCompOpFunctorIso.hom.naturality pC).symm
    have hb' : b.inv ≫ p' = pC := by rw [← hb, Iso.inv_hom_id_assoc]
    have hq' : q' = qC ≫ b.inv := by
      change SSet.opFunctorCompOpFunctorIso.inv.app _ ≫ opFunctor.map (E.inv ≫ E.hom ≫ opFunctor.map qC) = _
      rw [Iso.inv_hom_id_assoc]
      exact (SSet.opFunctorCompOpFunctorIso.inv.naturality qC).symm
    let h' := cartesianMappingSimplexOppositeComparison_overBase D p q hBase
    have hRev (j : Fin (n + 1)) :
        categoricalEquivalences (cartesianMappingSimplexFiberComparison D p q hBase j.rev) := by
      let v := cartesianMappingSimplexVertexMap j
      have P : IsPullback (pullback.fst pC v ≫ b.inv) (pullback.snd pC v) p' v := by
        refine (IsPullback.of_hasPullback pC v).of_iso (Iso.refl _) b.symm (Iso.refl _) (Iso.refl _)
          (by simp) (by simp) ?_ (by simp)
        simpa only [Iso.refl_hom, Category.comp_id, Category.id_comp, Iso.symm_hom] using hb'.symm
      have hEq : covariantMappingSimplexFiberComparison A p' q' h' j =
          covariantMappingSimplexFiberComparison A pC qC hC.overBase j ≫ P.isoPullback.hom := by
        apply pullback.hom_ext
        · rw [covariantMappingSimplexFiberComparison_fst, Category.assoc, P.isoPullback_hom_fst]
          dsimp only [v, cartesianMappingSimplexVertexMap]
          simp only [covariantMappingSimplexFiberComparison_fst_assoc, hq']
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      have hf : categoricalEquivalences (covariantMappingSimplexFiberComparison A p' q' h' j) := by
        rw [hEq]
        exact categoricalEquivalences.comp_mem _ _ (hC.fiberwise j) (categoricalEquivalences.of_isIso _)
      rw [cartesianMappingSimplexOppositeFiberComparison_eq D p q hBase j] at hf
      exact (SSet.categoricalEquivalences_op_iff _).1
        ((categoricalEquivalences.cancel_right_of_respectsIso _ _).1 hf)
    intro i
    exact Fin.rev_rev i ▸ hRev i.rev

/-- The coCartesian-fibration step from HTT Proposition 5.2.2.6 for a supplied
Cartesian replacement. -/
theorem IsCartesianMappingSimplexQuasiEquivalence.isCocartesianFibration_of_consecutive_leftAdjoints
    {n : ℕ} {D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}} {X : SSet.{u}} {p : X ⟶ Δ[n]}
    {q : cartesianMappingSimplex D ⟶ X} (h : IsCartesianMappingSimplexQuasiEquivalence D p q)
    (hD : ∀ i, (D.obj i).Quasicategory)
    (adjoints : ∀ i : Fin n, ∃ l,
      IsQuasicategoryLeftAdjoint l (D.map (homOfLE (Fin.castSucc_le_succ i)).op)) :
    IsCocartesianFibration p := by
  have hp := (isCartesianFibration_iff_shared p).2 h.cartesian
  apply hp.isCocartesianFibration_iff_consecutive_pullbacks.2
  intro i
  let e := SimplexCategory.mkOfLe i.castSucc i.succ (Fin.castSucc_le_succ i)
  let M := h.edgeCorrespondence e
  let g := D.map (homOfLE (Fin.castSucc_le_succ i)).op
  let : (D.obj (op i.castSucc)).Quasicategory := hD _
  let : (D.obj (op i.succ)).Quasicategory := hD _
  have hM : IsCartesianFibration M.projection := (isCartesianFibration_iff_shared _).2
    (h.restriction e).cartesian
  have hg : M.IsAssociatedRight g := h.edgeCorrespondence_isAssociatedRight e
  obtain ⟨l, A, _, hAg⟩ := adjoints i
  obtain ⟨N, rM, rA, hN, -, hEqM, hEqA, hOverM, hOverA, -⟩ :=
    CartesianIntervalCorrespondence.exists_commonCartesianIntervalCorrespondence M
      A.toIntervalCorrespondence g hM A.cartesian hg hAg
  have hCartM : categoricalFibrations (rM ≫ M.projection) := hOverM.symm ▸ hN.categoricalFibrations
  have hCartA : categoricalFibrations (rA ≫ A.projection) := hOverA.symm ▸ hN.categoricalFibrations
  have hM' := CartesianIntervalCorrespondence.isCocartesianFibration_iff_of_equivalence_over
    rM M.projection hM.categoricalFibrations hCartM hEqM
  have hA' := CartesianIntervalCorrespondence.isCocartesianFibration_iff_of_equivalence_over
    rA A.projection A.cartesian.categoricalFibrations hCartA hEqA
  rw [hOverM] at hM'
  rw [hOverA] at hA'
  exact hM'.1 (hA'.2 A.cocartesian)

/-- A left adjoint to a diagram transition is left-associated to the actual
edge correspondence of the prescribed Cartesian replacement. -/
theorem IsCartesianMappingSimplexQuasiEquivalence.edgeCorrespondence_isAssociatedLeft_of_adjunction
    {n : ℕ} {D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}} {X : SSet.{u}} {p : X ⟶ Δ[n]}
    {q : cartesianMappingSimplex D ⟶ X} (h : IsCartesianMappingSimplexQuasiEquivalence D p q)
    (hD : ∀ i, (D.obj i).Quasicategory) (e : ⦋1⦌ ⟶ ⦋n⦌)
    (f : D.obj (op (e.toOrderHom 0)) ⟶ D.obj (op (e.toOrderHom 1)))
    (hf : IsQuasicategoryLeftAdjoint f
      (D.map (homOfLE (e.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide))).op)) :
    (h.edgeCorrespondence e).IsAssociatedLeft f := by
  let M := h.edgeCorrespondence e
  let g := D.map (homOfLE (e.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide))).op
  let : (D.obj (op (e.toOrderHom 0))).Quasicategory := hD _
  let : (D.obj (op (e.toOrderHom 1))).Quasicategory := hD _
  have hM : IsCartesianFibration M.projection := (isCartesianFibration_iff_shared _).2
    (h.restriction e).cartesian
  have hg : M.IsAssociatedRight g := h.edgeCorrespondence_isAssociatedRight e
  obtain ⟨A, hAf, hAg⟩ := hf
  obtain ⟨N, rM, rA, hN, -, hEqM, hEqA, hOverM, hOverA, hM0, hA0, hM1, hA1⟩ :=
    CartesianIntervalCorrespondence.exists_commonCartesianIntervalCorrespondence M
      A.toIntervalCorrespondence g hM A.cartesian hg hAg
  have hCartM : categoricalFibrations (rM ≫ M.projection) := hOverM.symm ▸ hN.categoricalFibrations
  have hCartA : categoricalFibrations (rA ≫ A.projection) := hOverA.symm ▸ hN.categoricalFibrations
  have hM' := CartesianIntervalCorrespondence.isCocartesianFibration_iff_of_equivalence_over
    rM M.projection hM.categoricalFibrations hCartM hEqM
  have hA' := CartesianIntervalCorrespondence.isCocartesianFibration_iff_of_equivalence_over
    rA A.projection A.cartesian.categoricalFibrations hCartA hEqA
  rw [hOverM] at hM'
  rw [hOverA] at hA'
  have hNc := hA'.2 A.cocartesian
  have hMc := hM'.1 hNc
  have hNL := (CartesianIntervalCorrespondence.isAssociatedLeft_iff_of_equivalence N
    A.toIntervalCorrespondence rA f hOverA hA0 hA1 hEqA hNc A.cocartesian).2 hAf
  exact (CartesianIntervalCorrespondence.isAssociatedLeft_iff_of_equivalence N M rM f
    hOverM hM0 hM1 hEqM hNc hMc).1 hNL


set_option backward.isDefEq.respectTransparency false in
private theorem edgeCorrespondence_isAssociatedLeft_iff {n : ℕ}
    {A : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}} {X : SSet.{u}} {p : X ⟶ Δ[n]}
    {q : cartesianMappingSimplex A ⟶ X} (h : IsCartesianMappingSimplexQuasiEquivalence A p q)
    (e : ⦋1⦌ ⟶ ⦋n⦌) (f : A.obj (op (e.toOrderHom 0)) ⟶ A.obj (op (e.toOrderHom 1))) :
    (h.edgeCorrespondence e).IsAssociatedLeft f ↔
      ∃ F : A.obj (op (e.toOrderHom 0)) ⊗ Δ[1] ⟶ X,
        F ≫ p = snd _ _ ≫ stdSimplex.map e ∧
        intervalFace _ 0 ≫ F = cartesianMappingSimplexFiberComparison A p q h.overBase (e.toOrderHom 0) ≫ pullback.fst _ _ ∧
        intervalFace _ 1 ≫ F = f ≫ cartesianMappingSimplexFiberComparison A p q h.overBase (e.toOrderHom 1) ≫ pullback.fst _ _ ∧
        ∀ x, HigherToposTheory.IsCocartesianEdge p (intervalEdge x ≫ F) := by
  let M := h.edgeCorrespondence e
  let b := stdSimplex.map e
  let pb := IsPullback.of_hasPullback p b
  have hp := (isCartesianFibration_iff_shared _).2 h.cartesian
  have hSource : M.sourceInclusion ≫ M.projection = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
    change (M.source ≫ pullback.fst M.projection (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ≫ M.projection = _
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact SSet.comp_const _ _
  have hTarget : M.targetInclusion ≫ M.projection = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
    change (M.target ≫ pullback.fst M.projection (SSet.const (stdSimplex.obj₀Equiv.symm 1))) ≫ M.projection = _
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact SSet.comp_const _ _
  constructor
  · rintro ⟨G, hG⟩
    refine ⟨G.hom ≫ pullback.fst p b, ?_, ?_, ?_, fun x ↦ ?_⟩
    · have hOver : G.hom ≫ pullback.snd p b = snd _ _ := G.over
      rw [Category.assoc, pullback.condition, ← Category.assoc, hOver]
    · rw [← Category.assoc, G.atSource, h.edgeCorrespondence_sourceInclusion_fst]
    · rw [← Category.assoc, G.atTarget, Category.assoc, h.edgeCorrespondence_targetInclusion_fst]
    · rw [← Category.assoc]
      exact (hp.isCocartesianEdge_iff_isLocallyCocartesianEdge _).2
        ((isLocallyCocartesianEdge_iff_of_isPullback pb _).1 (hG x).isLocallyCocartesianEdge)
  · rintro ⟨F, hFp, hF0, hF1, hF⟩
    let G := pullback.lift F (snd _ _) hFp
    refine ⟨⟨G, pullback.lift_snd _ _ _, ?_, ?_⟩, fun x ↦ ?_⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hF0, h.edgeCorrespondence_sourceInclusion_fst]
      · change (intervalFace _ 0 ≫ G) ≫ pullback.snd p b = M.sourceInclusion ≫ M.projection
        rw [Category.assoc, pullback.lift_snd, intervalFace, lift_snd, hSource]
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hF1, Category.assoc, h.edgeCorrespondence_targetInclusion_fst]
      · change (intervalFace _ 1 ≫ G) ≫ pullback.snd p b = (f ≫ M.targetInclusion) ≫ M.projection
        rw [Category.assoc, pullback.lift_snd, intervalFace, lift_snd, Category.assoc, hTarget, SSet.comp_const]
    · apply HigherToposTheory.isCocartesianEdge_of_isPullback pb
      rw [Category.assoc, pullback.lift_fst]
      exact hF x

private abbrev edge01 : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.δ 2
private abbrev edge12 : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.δ 0
private abbrev edge02 : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.δ 1
private abbrev g01 (A : (Fin 3)ᵒᵖ ⥤ SSet.{u}) : A.obj (op 1) ⟶ A.obj (op 0) :=
  A.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)).op
private abbrev g12 (A : (Fin 3)ᵒᵖ ⥤ SSet.{u}) : A.obj (op 2) ⟶ A.obj (op 1) :=
  A.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide)).op
private abbrev g02 (A : (Fin 3)ᵒᵖ ⥤ SSet.{u}) : A.obj (op 2) ⟶ A.obj (op 0) :=
  A.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide)).op

set_option backward.isDefEq.respectTransparency false in
private theorem compose_adjoints_of_prescribed_triangle (A : (Fin 3)ᵒᵖ ⥤ SSet.{u})
    (hA : ∀ i, (A.obj i).Quasicategory)
    (f : A.obj (op 0) ⟶ A.obj (op 1)) (f' : A.obj (op 1) ⟶ A.obj (op 2))
    (hf : IsQuasicategoryLeftAdjoint f (g01 A)) (hf' : IsQuasicategoryLeftAdjoint f' (g12 A)) :
    IsQuasicategoryLeftAdjoint (f ≫ f') (g12 A ≫ g01 A) := by
  obtain ⟨X, p, q, h⟩ := exists_prescribed_cartesian_mapping_simplex_comparison A hA
  have hpCart := (isCartesianFibration_iff_shared _).2 h.cartesian
  have hpCocart : HigherToposTheory.IsCocartesianFibration p :=
    h.isCocartesianFibration_of_consecutive_leftAdjoints hA (by
      intro i
      fin_cases i
      · exact ⟨f, hf⟩
      · exact ⟨f', hf'⟩)
  let : SSet.InnerFibration p := hpCart.innerFibration
  let a := fun i ↦ cartesianMappingSimplexFiberComparison A p q h.overBase i ≫ pullback.fst _ _
  have hL01 := h.edgeCorrespondence_isAssociatedLeft_of_adjunction hA edge01 f hf
  have hL12 := h.edgeCorrespondence_isAssociatedLeft_of_adjunction hA edge12 f' hf'
  obtain ⟨F, hFp, hF0, hF1, hF⟩ := (edgeCorrespondence_isAssociatedLeft_iff h edge01 f).1 hL01
  obtain ⟨G, hGp, hG0, hG1, hG⟩ := (edgeCorrespondence_isAssociatedLeft_iff h edge12 f').1 hL12
  have hL02 : (h.edgeCorrespondence edge02).IsAssociatedLeft (f ≫ f') := by
    apply (edgeCorrespondence_isAssociatedLeft_iff h edge02 (f ≫ f')).2
    obtain ⟨H, hHp, hH0, hH1, hH⟩ :=
      exists_cocartesianCylinder_of_composable p (𝟙 (Δ[2] : SSet.{u})) (a 0) (a 1) (a 2) f f' F G
        (by rw [Category.comp_id]; exact hFp) (by rw [Category.comp_id]; exact hGp)
        hF0 hF1 hG0 hG1 hF hG
    refine ⟨H, ?_, hH0, hH1, hH⟩
    rw [hHp, Category.comp_id]
    rfl
  have hR02 : (h.edgeCorrespondence edge02).IsAssociatedRight (g02 A) :=
    h.edgeCorrespondence_isAssociatedRight edge02
  have hComp : g12 A ≫ g01 A = g02 A := by
    change A.map _ ≫ A.map _ = A.map _
    rw [← A.map_comp]
    exact congrArg A.map (Subsingleton.elim _ _)
  rw [hComp]
  refine ⟨{ toIntervalCorrespondence := h.edgeCorrespondence edge02
            sourceQuasicategory := hA _
            targetQuasicategory := hA _
            cartesian := (isCartesianFibration_iff_shared _).2 (h.restriction edge02).cartesian
            cocartesian := ?_ }, hL02, hR02⟩
  apply (isCocartesianFibration_iff_shared _).2
  exact cocartesianFibrations_of_isPullback (IsPullback.of_hasPullback p (stdSimplex.map edge02))
    ((isCocartesianFibration_iff_shared _).1 hpCocart)

/-- HTT Proposition 5.2.2.6, composition of adjunctions between quasicategories. -/

public theorem isQuasicategoryLeftAdjoint_comp {C D E : SSet.{u}}
    (f : C ⟶ D) (f' : D ⟶ E) (g : D ⟶ C) (g' : E ⟶ D)
    (hf : IsQuasicategoryLeftAdjoint f g) (hf' : IsQuasicategoryLeftAdjoint f' g') :
    IsQuasicategoryLeftAdjoint (f ≫ f') (g' ≫ g) := by
  let A : (Fin 3)ᵒᵖ ⥤ SSet.{u} := reverseFromOpposite 2 ⋙ ComposableArrows.mk₂ g' g
  have hC : C.Quasicategory := by obtain ⟨M, _, _⟩ := hf; exact M.sourceQuasicategory
  have hD : D.Quasicategory := by obtain ⟨M, _, _⟩ := hf; exact M.targetQuasicategory
  have hE : E.Quasicategory := by obtain ⟨M, _, _⟩ := hf'; exact M.targetQuasicategory
  have hA (i : (Fin 3)ᵒᵖ) : (A.obj i).Quasicategory := by
    obtain ⟨i⟩ := i
    fin_cases i
    · exact hC
    · exact hD
    · exact hE
  exact compose_adjoints_of_prescribed_triangle A hA f f' hf hf'


end HigherToposTheory
