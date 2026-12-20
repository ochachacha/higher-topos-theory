module

public import HigherToposTheory.Chapter5.PresentableFunctorQuasicategories
public import HigherToposTheory.Chapter5.UndercategoryFilteredColimits
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories
import all HigherToposTheory.Chapter5.UndercategoryFilteredColimits
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.FatUndercategoryEquivalence
import HigherToposTheory.Chapter5.CompactDiagramObjectsRelative
import HigherToposTheory.Chapter5.CompactColimits
import HigherToposTheory.Chapter5.FilteredRestriction
import HigherToposTheory.Chapter5.IdempotentCompletionSlice
import all HigherToposTheory.Chapter5.IndEquivalenceCriterion
import all HigherToposTheory.Chapter5.IndUniversalPropertyFixedAmbient
import HigherToposTheory.Chapter5.FactorizationSystemUniverseLift
import all LeanFormalizations.Quasicategories.BasedKanMappingLoops
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks

/-!
# Presentability of undercategories of small diagrams

[HTT Proposition 5.5.3.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=487)
uses the join of the original diagram shape and the shape of the diagram in its undercategory.
For accessibility, a colimit of the original diagram gives a comparison with the
undercategory of its apex. At a rank where this apex is compact, the compact-generator
slices give the filtered presentations used in HTT Proposition 5.4.5.15. The point
case of the fat undercategory gives the compactness test using source evaluation.
The resulting lifted Ind-presentation lands in the original ordinary undercategory.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory

section Iterated

variable {K I C : SSet.{w}} {p : K ⟶ C}

set_option backward.isDefEq.respectTransparency false in
/-- The iterated undercategory comparison retains the original free target in `C`. -/
@[reassoc]
theorem simplicialUndercategoryIteratedIso_projection (q₀ : I ⟶ simplicialUndercategory p) :
    (simplicialUndercategoryIteratedIso q₀).hom ≫ simplicialUndercategoryProjection
        (simplicialUndercategoryHomEquiv p I q₀).val =
      simplicialUndercategoryProjection q₀ ≫ simplicialUndercategoryProjection p := by
  let Z := simplicialUndercategory q₀
  let e := (simplicialUndercategoryIteratedIso q₀).hom
  let q := (simplicialUndercategoryHomEquiv p I q₀).val
  have h : simplicialJoinInr (simplicialJoin K I) Z ≫ (joinAssoc K I Z).hom =
      simplicialJoinInr I Z ≫ simplicialJoinInr K (simplicialJoin I Z) := by
    have he : simplicialJoinBifunctor.map (simplicialJoinInr K I ×ₘ 𝟙 Z) ≫
        (joinAssoc K I Z).hom = simplicialJoinInr K (simplicialJoin I Z) :=
      LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator K I Z
    rw [← he, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
  change e ≫ simplicialUndercategoryProjection q = _
  have hcomp : (simplicialUndercategoryHomEquiv q Z (𝟙 Z ≫ e)).val =
      (joinAssoc K I Z).hom ≫
        (simplicialUndercategoryHomEquiv p _ (simplicialUndercategoryHomEquiv q₀ Z (𝟙 Z)).val).val :=
    simplicialUndercategoryHomEquiv_comp_iteratedIso_hom q₀ (𝟙 Z)
  rw [← Category.id_comp e, simplicialUndercategoryProjection_homEquiv q,
    hcomp, ← Category.assoc, h, Category.assoc,
    ← simplicialUndercategoryProjection_homEquiv p, ← Category.assoc,
    ← simplicialUndercategoryProjection_homEquiv q₀, Category.id_comp]

/-- A cone over the joined diagram gives a cone over the supplied diagram in the literal
undercategory. Its join transpose is the given cone, with its original apex. -/
theorem exists_cone_of_joinTranspose (q₀ : I ⟶ simplicialUndercategory p)
    (d : simplicialRightCone (simplicialJoin K I) ⟶ C)
    (hd : simplicialRightConeDiagram.app (simplicialJoin K I) ≫ d =
      (simplicialUndercategoryHomEquiv p I q₀).val) :
    ∃ c : simplicialRightCone I ⟶ simplicialUndercategory p,
      simplicialRightConeDiagram.app I ≫ c = q₀ ∧
      (LeanFormalizations.Quasicategories.simplicialJoinAssociator K I Δ[0]).hom ≫
        (simplicialUndercategoryHomEquiv p _ c).val = d ∧
      simplicialRightConePoint.app I ≫ c ≫ simplicialUndercategoryProjection p =
        simplicialRightConePoint.app (simplicialJoin K I) ≫ d := by
  let w := (iteratedJoinEquiv q₀ Δ[0]).symm ⟨d, hd⟩
  have hw := congrArg Subtype.val ((iteratedJoinEquiv q₀ Δ[0]).apply_symm_apply ⟨d, hd⟩)
  change (joinAssoc K I Δ[0]).hom ≫ (simplicialUndercategoryHomEquiv p _ w.val).val = d at hw
  refine ⟨w.val, w.property, hw, ?_⟩
  change simplicialJoinInr I Δ[0] ≫ w.val ≫ simplicialUndercategoryProjection p =
    simplicialJoinInr (simplicialJoin K I) Δ[0] ≫ d
  rw [← hw, ← Category.assoc, simplicialUndercategoryProjection_homEquiv,
    simplicialUndercategoryHomEquiv_naturality, ← Category.assoc, ← Category.assoc]
  change simplicialJoinInr K Δ[0] ≫
      (simplicialJoinBifunctor.map (𝟙 K ×ₘ simplicialJoinInr I Δ[0]) ≫ _) =
    simplicialJoinInr (simplicialJoin K I) Δ[0] ≫ ((joinAssoc K I Δ[0]).hom ≫ _)
  have he : simplicialJoinBifunctor.map (simplicialJoinInl K I ×ₘ 𝟙 (Δ[0] : SSet.{w})) ≫
      (joinAssoc K I Δ[0]).hom = simplicialJoinBifunctor.map (𝟙 K ×ₘ simplicialJoinInr I Δ[0]) :=
    LeanFormalizations.Quasicategories.simplicialJoinMapInl_comp_associator K I Δ[0]
  rw [← he, ← Category.assoc, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
  exact Category.assoc _ _ _

end Iterated

/-- A small diagram in the literal undercategory has an original colimit cone, obtained
by transposing a colimit cone on the joined diagram in `C`. -/
theorem HasSmallColimitsIn.exists_undercategory_colimit_of_join
    {K J C : SSet.{w}} [FunctorToTypes.Small.{u} K] [FunctorToTypes.Small.{u} J]
    (hC : HasSmallColimitsIn.{u, w} C) {p : K ⟶ C} (q : J ⟶ simplicialUndercategory p) :
    ∃ (d : simplicialRightCone (simplicialJoin K J) ⟶ C)
      (c : simplicialRightCone J ⟶ simplicialUndercategory p),
      simplicialRightConeDiagram.app (simplicialJoin K J) ≫ d =
        (simplicialUndercategoryHomEquiv p J q).val ∧
      IsColimitDiagram d ∧ simplicialRightConeDiagram.app J ≫ c = q ∧ IsColimitDiagram c ∧
      (LeanFormalizations.Quasicategories.simplicialJoinAssociator K J Δ[0]).hom ≫
        (simplicialUndercategoryHomEquiv p _ c).val = d ∧
      simplicialRightConePoint.app J ≫ c ≫ simplicialUndercategoryProjection p =
        simplicialRightConePoint.app (simplicialJoin K J) ≫ d := by
  let : FunctorToTypes.Small.{u} (simplicialJoin K J) :=
    smallJoin (inferInstanceAs (FunctorToTypes.Small.{u} K))
      (inferInstanceAs (FunctorToTypes.Small.{u} J))
  obtain ⟨d, hd, hdColim⟩ := hC (simplicialJoin K J) (simplicialUndercategoryHomEquiv p J q).val
  obtain ⟨c, hc, hcd, hApex⟩ := exists_cone_of_joinTranspose q d hd
  exact ⟨d, c, hd, hdColim, hc, (isColimitDiagram_iff_isColimitDiagram_joinTranspose c).2
    (hcd ▸ hdColim), hcd, hApex⟩

/-- The ordinary undercategory admits all colimits at the original fixed smallness bound. -/
theorem HasSmallColimitsIn.simplicialUndercategory {K C : SSet.{w}} [FunctorToTypes.Small.{u} K]
    (hC : HasSmallColimitsIn.{u, w} C) (p : K ⟶ C) :
    HasSmallColimitsIn.{u, w} (simplicialUndercategory p) := by
  intro J _ q
  obtain ⟨_, c, _, _, hc, hColim, _, _⟩ := hC.exists_undercategory_colimit_of_join q
  exact ⟨c, hc, hColim⟩

/-- The projection from an undercategory of a rank-small diagram in a filtered
quasicategory is cofinal. Apply filtered restriction to each point comma. -/
theorem IsKappaFiltered.isCofinal_undercategoryProjection {K E : SSet.{w}}
    {κ : Cardinal.{v}} (hE : IsKappaFiltered E κ) (hK : HasCardinalLT K.N κ) (p : K ⟶ E) :
    IsCofinal (simplicialUndercategoryProjection p) := by
  let : E.Quasicategory := hE.1
  obtain ⟨hU, hπ⟩ := hE.undercategoryProjection_kappaCofinal hK p
  apply (isCofinal_iff_isWeaklyContractible_pullback _).2
  intro y
  have hPoint : HasCardinalLT (Δ[0] : SSet.{w}).N κ :=
    ((isKappaSmall_aleph0_iff (Δ[0] : SSet.{w})).2 inferInstance).of_le hE.2.1.aleph0_le
  exact (isKappaFiltered_filteredRestriction hE.2.1 hU hE hπ (SSet.const y) hPoint).isWeaklyContractible

set_option backward.isDefEq.respectTransparency false in
/-- Restricting a colimit cone on a filtered generator slice to the undercategory of the
given rank-small diagram produces a colimit in the original undercategory. The apex
classifies the restriction of the original generator-slice cone along the given diagram. -/
theorem exists_undercategory_colimit_of_filtered_generator_slice
    {K E V C : SSet.{w}} [C.Quasicategory] {κ : Cardinal.{v}}
    (hE : IsKappaFiltered E κ) (hK : HasCardinalLT K.N κ)
    (s : K ⟶ E) (d : simplicialRightCone E ⟶ C) (hd : IsColimitDiagram d)
    (r : E ⟶ C) (hr : simplicialRightConeDiagram.app E ≫ d = r)
    (j : V ⟶ simplicialUndercategory s) (hj : IsCofinal j) (hV : IsWeaklyContractible V) :
    ∃ c : simplicialRightCone V ⟶ simplicialUndercategory (s ≫ r),
      IsColimitDiagram c ∧
      simplicialRightConeDiagram.app V ≫ c ≫ simplicialUndercategoryProjection (s ≫ r) =
        j ≫ simplicialUndercategoryProjection s ≫ r ∧
      (simplicialUndercategoryHomEquiv (s ≫ r) Δ[0]
        (simplicialRightConePoint.app V ≫ c)).val = simplicialRightConeFunctor.map s ≫ d := by
  let q := (simplicialUndercategoryHomEquiv s V j).val
  let q₀ := (simplicialUndercategoryHomEquiv (s ≫ r) V).symm ⟨q ≫ r,
    by rw [← Category.assoc, (simplicialUndercategoryHomEquiv s V j).property]⟩
  have hq₀ : (simplicialUndercategoryHomEquiv (s ≫ r) V q₀).val = q ≫ r :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hqCof : IsCofinal q := by
    apply (isCofinal_comp_iff_of_isRightAnodyne
      (isRightAnodyne_simplicialJoinInr_of_isWeaklyContractible (K := K) hV) q).1
    rw [show simplicialJoinInr K V ≫ q = j ≫ simplicialUndercategoryProjection s from
      (simplicialUndercategoryProjection_homEquiv s j).symm]
    exact IsCofinal.comp hj (hE.isCofinal_undercategoryProjection hK s)
  let e := simplicialRightConeFunctor.map q ≫ d
  have he : IsColimitDiagram e := (hqCof.isColimitDiagram_reindex_iff d).2 hd
  have heBase : simplicialRightConeDiagram.app (simplicialJoin K V) ≫ e =
      (simplicialUndercategoryHomEquiv (s ≫ r) V q₀).val := by
    dsimp only [e]
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Functor.id_map,
      Category.assoc, hr, hq₀]
  obtain ⟨c, hc, hTranspose, _⟩ := exists_cone_of_joinTranspose q₀ e heBase
  refine ⟨c, (isColimitDiagram_iff_isColimitDiagram_joinTranspose c).2 (hTranspose ▸ he), ?_, ?_⟩
  · rw [← Category.assoc, hc]
    change q₀ ≫ _ = _
    rw [simplicialUndercategoryProjection_homEquiv, hq₀, ← Category.assoc,
      ← simplicialUndercategoryProjection_homEquiv s j, Category.assoc]
  · rw [simplicialUndercategoryHomEquiv_naturality]
    have hassoc : simplicialJoinBifunctor.map (simplicialJoinInl K V ×ₘ 𝟙 (Δ[0] : SSet.{w})) ≫
        (joinAssoc K V Δ[0]).hom =
      simplicialJoinBifunctor.map (𝟙 K ×ₘ simplicialRightConePoint.app V) :=
      simplicialJoinMapInl_comp_associator K V Δ[0]
    have hTranspose' : (joinAssoc K V Δ[0]).hom ≫
        (simplicialUndercategoryHomEquiv (s ≫ r) (simplicialJoin V Δ[0]) c).val = e := hTranspose
    change simplicialJoinBifunctor.map (𝟙 K ×ₘ simplicialRightConePoint.app V) ≫
      (simplicialUndercategoryHomEquiv (s ≫ r) (simplicialJoin V Δ[0]) c).val = _
    rw [← hassoc, Category.assoc, hTranspose']
    change simplicialRightConeFunctor.map (simplicialJoinInl K V) ≫
      simplicialRightConeFunctor.map q ≫ d = _
    rw [← Category.assoc, ← Functor.map_comp, (simplicialUndercategoryHomEquiv s V j).property]

private theorem arrowEndpoint_eq_evalAtVertex (C : SSet.{w}) (i : Fin 2) :
    arrowEndpoint C i = evalAtVertex (stdSimplex.obj₀Equiv.symm i) C := by
  rw [← Category.id_comp (evalAtVertex _ C), comp_evalAtVertex, uncurry_id_eq_ev,
    arrowEndpoint, leftCylinderEndpoint]

set_option backward.isDefEq.respectTransparency false in
/-- A point of the undercategory is compact at the chosen rank if the source and its
original target are compact. The fat point undercategory is the strict source fiber of
the arrow category. -/
theorem isSmallKappaCompact_pointUndercategory_of_projection
    {C : SSet.{w}} [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (hC : HasSmallKappaFilteredColimits.{w, v, u} C κ) (p : (Δ[0] : SSet.{w}) ⟶ C)
    (hp : IsSmallKappaCompact.{w, v, u} p κ)
    (x : (Δ[0] : SSet.{w}) ⟶ simplicialUndercategory p)
    (hx : IsSmallKappaCompact.{w, v, u} (x ≫ simplicialUndercategoryProjection p) κ) :
    IsSmallKappaCompact.{w, v, u} x κ := by
  let D := (ihom (Δ[1] : SSet.{w})).obj C
  let a := SSet.yonedaEquiv p
  have ha : SSet.const a = p := (SSet.yonedaEquiv_symm_zero a).symm.trans
    (SSet.yonedaEquiv.symm_apply_apply p)
  let F := fixedSourceArrows a
  let i := fixedSourceArrowsInclusion a
  let z : (Δ[0] : SSet.{w}) ⟶ F :=
    x ≫ fatUndercategoryComparison p ≫ (fatUndercategoryPointIso p).hom
  let : D.Quasicategory := quasicategory_ihom _ _
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  have hfib : categoricalFibrations (arrowEndpoint C 0) := by
    rw [sourceEndpoint_eq_pre]
    exact categoricalFibrations.comp_mem _ _ (categoricalFibrations_diagramRestriction _)
      (categoricalFibrations.of_isIso _)
  let pb := IsPullback.of_hasPullback (arrowEndpoint C 0) (SSet.const a : Δ[0] ⟶ C)
  have h := IsJoyalHomotopyCartesian.of_isPullback pb hfib
  let : (pullback (arrowEndpoint C 0) (SSet.const a : Δ[0] ⟶ C)).Quasicategory :=
    (SSet.quasicategory_and_isofibration_of_isPullback pb
    ((categoricalFibrations_iff_quasicategoryIsofibrations _).1 hfib)).1
  let : F.Quasicategory := inferInstanceAs
    (pullback (arrowEndpoint C 0) (SSet.const a : Δ[0] ⟶ C)).Quasicategory
  have ht {K : SSet.{w}} (hK : IsKappaFiltered K κ)
      (c : simplicialRightCone K ⟶ (Δ[0] : SSet.{w})) : IsColimitDiagram c := by
    rw [SSet.stdSimplex.isTerminalObj₀.hom_ext c (SSet.const (stdSimplex.obj₀Equiv.symm 0))]
    exact isColimitDiagram_const_of_isWeaklyContractible hK.isWeaklyContractible _
  have hT : HasSmallKappaFilteredColimits.{w, v, u} (Δ[0] : SSet.{w}) κ := by
    intro K _ hK d
    let c := SSet.stdSimplex.isTerminalObj₀.from (simplicialRightCone K)
    exact ⟨c, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, ht hK c⟩
  have haCont : PreservesSmallKappaFilteredColimits.{w, v, u} (SSet.const a : Δ[0] ⟶ C) κ := by
    intro K _ hK c _
    change IsColimitDiagram (K := K) (c ≫ SSet.const a)
    rw [SSet.comp_const]
    exact isColimitDiagram_const_of_isWeaklyContractible hK.isWeaklyContractible a
  have hEval : PreservesSmallKappaFilteredColimits.{w, v, u} (arrowEndpoint C 0) κ := by
    intro K _ hK c hc
    rw [arrowEndpoint_eq_evalAtVertex]
    exact (isColimitDiagram_functorSimplicialSet_iff c (fun s ↦ hC hK _)).1 hc _
  have hSource : z ≫ i ≫ arrowEndpoint C 0 = p := by
    rw [show i ≫ arrowEndpoint C 0 = pullback.snd _ _ ≫ SSet.const a from
      pullback.condition, ← Category.assoc, SSet.comp_const, ha]
  have ht' : (z ≫ i) ≫ arrowEndpoint C 1 = x ≫ simplicialUndercategoryProjection p := by
    rw [Category.assoc, show i ≫ arrowEndpoint C 1 = fixedSourceArrowsTarget a from rfl]
    dsimp only [z, a]
    rw [Category.assoc, Category.assoc, fatUndercategoryPointIso_hom_target,
      fatUndercategoryComparison_projection]
  have hArrow : IsSmallKappaCompact.{w, v, u} (z ≫ i) κ := by
    let f := (functionSpaceVertexEquiv (Δ[1] : SSet.{w}) C).symm (SSet.yonedaEquiv (z ≫ i))
    have hf : diagramPoint f = z ≫ i := by
      apply SSet.yonedaEquiv.injective
      change functionSpaceVertexEquiv (Δ[1] : SSet.{w}) C f = SSet.yonedaEquiv (z ≫ i)
      exact Equiv.apply_symm_apply _ _
    rw [← hf]
    apply isSmallKappaCompact_diagramPoint_of_vertexwise hκ hC
      (HasCardinalLT.of_le ((isKappaSmall_aleph0_iff (Δ[1] : SSet.{w})).2 inferInstance) hκ.aleph0_le)
    intro s
    rw [← stdSimplex.obj₀Equiv.symm_apply_apply s, ← diagramPoint_arrowEndpoint_vertex, hf]
    generalize stdSimplex.obj₀Equiv s = j
    fin_cases j
    · change IsSmallKappaCompact.{w, v, u} ((z ≫ i) ≫ arrowEndpoint C 0) κ
      rw [Category.assoc, hSource]
      exact hp
    · change IsSmallKappaCompact.{w, v, u} ((z ≫ i) ≫ arrowEndpoint C 1) κ
      rw [ht']
      exact hx
  have hPoint : IsSmallKappaCompact.{w, v, u} (z ≫ pullback.snd _ _) κ := by
    intro K _ hK c _
    let e := uliftStdIso.{w, w + 1} ⦋0⦌
    let t := stdSimplex.obj₀Equiv.symm (0 : Fin 1)
    let f := corepresentingSpaces (z ≫ pullback.snd _ _)
    have he : liftCorepresentingCone c ≫ e.hom = SSet.const t :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    have hc : liftCorepresentingCone c ≫ f =
        SSet.const ((e.inv ≫ f).app (op ⦋0⦌) t) := by
      calc
        _ = (liftCorepresentingCone c ≫ e.hom) ≫ (e.inv ≫ f) := by
          rw [Category.assoc, Iso.hom_inv_id_assoc]
        _ = _ := by rw [he, SSet.const_comp]
    change IsColimitDiagram (liftCorepresentingCone c ≫ f)
    rw [hc]
    have hLift := (isKappaFiltered_ulift_iff K κ).2 ((isKappaFiltered_iff_shared K κ).1 hK)
    exact isColimitDiagram_const_of_isWeaklyContractible
      ((isKappaFiltered_iff_shared _ κ).2 hLift).isWeaklyContractible _
  have hBase : IsSmallKappaCompact.{w, v, u}
      ((z ≫ pullback.snd _ _) ≫ (SSet.const a : Δ[0] ⟶ C)) κ := by
    exact (SSet.comp_const _ a).trans ha ▸ hp
  have hz : IsSmallKappaCompact.{w, v, u} z κ :=
    (h.smallKappaFilteredColimits_and_compactObjects hκ (hC.diagramCategory Δ[1]) hT
    hEval haCont).2 z hArrow hPoint hBase
  let f : simplicialUndercategory p ⟶ F :=
    fatUndercategoryComparison p ≫ (fatUndercategoryPointIso p).hom
  have hf : categoricalEquivalences f := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_fatUndercategoryComparison p) (categoricalEquivalences.of_isIso _)
  exact @isSmallKappaCompact_of_equivalence.{w, v, u} _ _ _ _ κ f hf x hz

private theorem small_undercategory {K C : SSet.{w}} [hK : FunctorToTypes.Small.{u} K]
    [hC : FunctorToTypes.Small.{u} C] (p : K ⟶ C) :
    FunctorToTypes.Small.{u} (simplicialUndercategory p) := by
  intro d
  let T := SSet.stdSimplex.{w}.obj d.unop
  let hT : FunctorToTypes.Small.{u} T := fun t ↦ by
    let : Finite (T.obj t) := Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
    infer_instance
  let hJ := smallJoin hK hT
  let (t : SimplexCategoryᵒᵖ) : Small.{u} ((simplicialJoin K T).obj t) := hJ t
  let (t : SimplexCategoryᵒᵖ) : Small.{u} (C.obj t) := hC t
  let e := simplicialUndercategoryHomEquiv p T
  let encode (x : (simplicialUndercategory p).obj d) (t : SimplexCategoryᵒᵖ) :
      (simplicialJoin K T).obj t → C.obj t := (e (SSet.yonedaEquiv.symm x)).val.app t
  apply small_of_injective (f := encode)
  intro x y h
  apply SSet.yonedaEquiv.symm.injective
  apply e.injective
  apply Subtype.ext
  apply SSet.hom_ext
  intro t
  apply ConcreteCategory.hom_ext
  intro z
  exact congrFun (congrFun h t) z

private theorem exists_small_comparison_undercategory {K B C : SSet.{w}}
    [FunctorToTypes.Small.{u} K] [FunctorToTypes.Small.{u} B] [B.Quasicategory] [C.Quasicategory]
    (g : B ⟶ C) (hg : categoricalEquivalences g) (p : K ⟶ C) :
    ∃ (V : SSet.{w}) (_ : FunctorToTypes.Small.{u} V) (_ : V.Quasicategory)
      (j : V ⟶ simplicialUndercategory p), categoricalEquivalences j := by
  obtain ⟨b, hgb, hbg⟩ := (SSet.categoricalEquivalences_iff_exists_inverse g).1 hg
  have hb := (SSet.categoricalEquivalences_iff_exists_inverse b).2 ⟨g, hbg, hgb⟩
  let V := simplicialUndercategory (p ≫ b)
  let : V.Quasicategory := quasicategory_simplicialUndercategory (p ≫ b)
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  let f := simplicialUndercategoryChange p (𝟙 K) b (r := p ≫ b) (Category.id_comp _)
  have hf : categoricalEquivalences f := categoricalEquivalences_simplicialUndercategoryChange p b hb
  obtain ⟨j, hfj, hjf⟩ := (SSet.categoricalEquivalences_iff_exists_inverse f).1 hf
  exact ⟨V, small_undercategory (p ≫ b), inferInstance, j,
    (SSet.categoricalEquivalences_iff_exists_inverse j).2 ⟨f, hjf, hfj⟩⟩

open FunctorAccessibility

set_option backward.isDefEq.respectTransparency false in
private theorem small_joinComma {B C : SSet.{u + 1}} [hB : FunctorToTypes.Small.{u} B]
    (hC : HasSmallFixedVertexSimplices C) (i : B ⟶ C) (y : (Δ[0] : SSet.{u + 1}) ⟶ C) :
    FunctorToTypes.Small.{u} (joinComma i y) := by
  rintro ⟨⟨n⟩⟩
  let T := (Δ[n] : SSet.{u + 1})
  let R := simplicialRightCone T
  let π := simplicialOvercategoryProjection y
  let L := joinComma i y
  let Cone (b : B _⦋n⦌) := {d : R ⟶ C //
    simplicialRightConeDiagram.app T ≫ d = SSet.yonedaEquiv.symm b ≫ i ∧
    simplicialRightConePoint.app T ≫ d = y}
  let : Small.{u} (B _⦋n⦌) := hB (op ⦋n⦌)
  let (b : B _⦋n⦌) : Small.{u} (Cone b) := by
    by_cases hb : Nonempty (Cone b)
    · let d₀ := Classical.choice hb
      let : FunctorToTypes.Small.{u} R := fun d ↦
        small_of_injective (((simplicialJoinStdIso.{u + 1} n 0).app d).toEquiv.injective)
      let v := d₀.val.app (op ⦋0⦌)
      let : Small.{u} {d : R ⟶ C // ∀ x : R _⦋0⦌, d.app (op ⦋0⦌) x = v x} := hC.small_maps v
      let encode (d : Cone b) : {d : R ⟶ C // ∀ x : R _⦋0⦌, d.app (op ⦋0⦌) x = v x} :=
        ⟨d.val, fun x ↦ by
          rcases simplicialJoin_vertex_mem_range T (Δ[0] : SSet.{u + 1}) x with ⟨a, rfl⟩ | ⟨a, rfl⟩
          · exact ConcreteCategory.congr_hom
              (NatTrans.congr_app (d.property.1.trans d₀.property.1.symm) (op ⦋0⦌)) a
          · exact ConcreteCategory.congr_hom
              (NatTrans.congr_app (d.property.2.trans d₀.property.2.symm) (op ⦋0⦌)) a⟩
      apply small_of_injective (f := encode)
      intro d d' e
      apply Subtype.ext
      exact congrArg (fun c : {d : R ⟶ C // ∀ x : R _⦋0⦌, d.app (op ⦋0⦌) x = v x} ↦ c.val) e
    · let : IsEmpty (Cone b) := not_nonempty_iff.mp hb
      exact small_of_injective (f := fun _ : Cone b ↦ PUnit.unit) fun d _ _ ↦ isEmptyElim d
  let encode (z : L _⦋n⦌) : Σ b, Cone b := by
    let a : T ⟶ L := SSet.yonedaEquiv.symm z
    let b := (pullback.snd π i).app _ z
    let d := simplicialOvercategoryHomEquiv y T (a ≫ pullback.fst π i)
    refine ⟨b, d.val, ?_, d.property⟩
    change simplicialJoinInl T Δ[0] ≫ d.val = _
    rw [← simplicialOvercategoryProjection_homEquiv, Category.assoc, pullback.condition,
      ← Category.assoc, SSet.yonedaEquiv_symm_comp]
  apply small_of_injective (f := encode)
  intro a b h
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · exact (simplicialOvercategoryHomEquiv y T).injective (Subtype.ext
      (congrArg (fun z : Σ b, Cone b ↦ z.2.val) h))
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact congrArg Sigma.fst h

set_option backward.isDefEq.respectTransparency false in
private theorem exists_small_comparison_joinComma {B Q C : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} B] [B.Quasicategory] [Q.Quasicategory] [C.Quasicategory]
    (hC : HasSmallFixedVertexSimplices C) (i : Q ⟶ C) (g : B ⟶ Q)
    (hg : categoricalEquivalences g) (y : (Δ[0] : SSet.{u + 1}) ⟶ C) :
    ∃ (L : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} L) (_ : L.Quasicategory)
      (m : L ⟶ joinComma i y), categoricalEquivalences m := by
  let π := simplicialOvercategoryProjection y
  let j := g ≫ i
  let L := joinComma j y
  let m : L ⟶ joinComma i y := pullback.lift (pullback.fst π j) (pullback.snd π j ≫ g) (by
    rw [Category.assoc, pullback.condition])
  have hπ := quasicategoryIsofibrations_of_isRightFibration (isRightFibration_simplicialOvercategoryProjection y)
  let : L.Quasicategory :=
    (SSet.quasicategory_and_isofibration_of_isPullback (IsPullback.of_hasPullback π j) hπ).1
  have hm : categoricalEquivalences m :=
    categoricalEquivalences_of_pullbackMap
      (IsPullback.of_hasPullback π j).flip (IsPullback.of_hasPullback π i).flip hπ hπ
      (Category.comp_id _) (by simp) hg (categoricalEquivalences.id_mem _) (categoricalEquivalences.id_mem _)
      (pullback.lift_snd _ _ _) ((pullback.lift_fst _ _ _).trans (Category.comp_id _).symm)
  exact ⟨L, small_joinComma hC j y, inferInstance, m, hm⟩

private theorem smallFilteredColimits_undercategory {K C : SSet.{w}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hC : HasSmallKappaFilteredColimits.{w, v, u} C κ) (p : K ⟶ C) :
    HasSmallKappaFilteredColimits.{w, v, u} (simplicialUndercategory p) κ := by
  intro J _ hJ q
  let q' := q ≫ simplicialUndercategoryProjection p
  obtain ⟨d, hd, hc⟩ := hC hJ q'
  have hTriv := trivialKanFibrations_simplicialUndercategoryPostcomp_projection q hJ.isWeaklyContractible
  obtain ⟨z, hz⟩ := (exists_isInitial_iff_of_trivialKanFibrations hTriv).2
    ⟨(simplicialUndercategoryVertexEquiv q').symm ⟨d, hd⟩, by
      change IsInfinityColimit q' _
      rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
      exact hc⟩
  exact ⟨(simplicialUndercategoryVertexEquiv q z).val,
    (simplicialUndercategoryVertexEquiv q z).property, (isInfinityColimit_iff_isColimitDiagram q z).1 hz⟩

set_option backward.isDefEq.respectTransparency false in
private theorem pointUndercategory_generation
    {B C : SSet.{u + 1}} [FunctorToTypes.Small.{u} B] [B.Quasicategory] [C.Quasicategory]
    {τ : Cardinal.{u}} (hC : HasSmallKappaFilteredColimits.{u + 1, u, u} C τ)
    (hSmall : HasSmallFixedVertexSimplices C)
    (P : ObjectProperty C.HomotopyCategory)
    (hCompact : ∀ z : (Δ[0] : SSet.{u + 1}) ⟶ (fullSubcategory C P : SSet.{u + 1}),
      IsSmallKappaCompact.{u + 1, u, u} (z ≫ (fullSubcategory C P).ι) τ)
    (g : B ⟶ (fullSubcategory C P : SSet.{u + 1})) (hg : categoricalEquivalences g)
    (hGen : ∀ y : C _⦋0⦌, ∃ (J : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} J)
      (d : J ⟶ (fullSubcategory C P : SSet.{u + 1})) (c : simplicialRightCone J ⟶ C),
      IsKappaFiltered J τ ∧ IsColimitDiagram c ∧
      simplicialRightConeDiagram.app J ≫ c = d ≫ (fullSubcategory C P).ι ∧
      simplicialRightConePoint.app J ≫ c = SSet.const y)
    (p : (Δ[0] : SSet.{u + 1}) ⟶ (fullSubcategory C P : SSet.{u + 1}))
    (x : (simplicialUndercategory (p ≫ (fullSubcategory C P).ι)) _⦋0⦌) :
    let i := (fullSubcategory C P).ι
    let m := simplicialUndercategoryPostcomp p i
    ∃ (V : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} V)
      (b : V ⟶ simplicialUndercategory p) (c : simplicialRightCone V ⟶ simplicialUndercategory (p ≫ i)),
      IsKappaFiltered V τ ∧ IsColimitDiagram c ∧
      simplicialRightConeDiagram.app V ≫ c = b ≫ m ∧ colimitConeApex c = x := by
  let Q := fullSubcategory C P
  let i := Q.ι
  let p' := p ≫ i
  let a := (simplicialUndercategoryVertexEquiv p' x).val
  let y := SSet.yonedaEquiv (simplicialRightConePoint.app (Δ[0] : SSet.{u + 1}) ≫ a)
  let E := joinComma i (SSet.const y)
  let r : E ⟶ Q := pullback.snd (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ C)) i
  let d := joinCommaCone i (SSet.const y)
  have hBase : simplicialRightConeDiagram.app (Δ[0] : SSet.{u + 1}) ≫ a = p' :=
    (simplicialUndercategoryVertexEquiv p' x).property
  have hTip : simplicialRightConePoint.app (Δ[0] : SSet.{u + 1}) ≫ a = SSet.const y :=
    (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (SSet.yonedaEquiv_symm_zero y)
  let s := joinCommaOfCone i (SSet.const y) p a hBase hTip
  have hs : s ≫ r = p := joinCommaOfCone_source i (SSet.const y) p a hBase hTip
  have hd : simplicialRightConeDiagram.app E ≫ d = r ≫ i := joinCommaCone_base i (SSet.const y)
  obtain ⟨J, hJSmall, j₀, c₀, hJ, hc₀, hbc, htc⟩ := hGen y
  let : FunctorToTypes.Small.{u} J := hJSmall
  obtain ⟨hE, _, hdCol⟩ := filteredCanonicalSlice_of_smallCompactPresentation P
    (SSet.const y) j₀ c₀ hbc htc hC hJ hc₀ hCompact
  let : E.Quasicategory := hE.1
  obtain ⟨L, hL, hLQ, k, hk⟩ := exists_small_comparison_joinComma hSmall i g hg (SSet.const y)
  let : FunctorToTypes.Small.{u} L := hL
  let : L.Quasicategory := hLQ
  let : FunctorToTypes.Small.{u} (Δ[0] : SSet.{u + 1}) := fun t ↦ by
    let : Finite ((Δ[0] : SSet.{u + 1}).obj t) := Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
    infer_instance
  obtain ⟨V, hV, hVQ, j, hj⟩ := exists_small_comparison_undercategory k hk s
  let : FunctorToTypes.Small.{u} V := hV
  let : V.Quasicategory := hVQ
  let : (simplicialUndercategory s).Quasicategory := quasicategory_simplicialUndercategory s
  have hPoint : HasCardinalLT (Δ[0] : SSet.{u + 1}).N τ :=
    ((isKappaSmall_aleph0_iff _).2 inferInstance).of_le hE.2.1.aleph0_le
  have hVF := (isKappaFiltered_iff_of_categoricalEquivalence hj).2 (hE.simplicialUndercategory hPoint s)
  have hCof := isCofinal_of_isCategoricalEquivalence (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hj)
  have hs' : s ≫ (r ≫ i) = p' := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ i) hs)
  have hCone := exists_undercategory_colimit_of_filtered_generator_slice hE hPoint s d hdCol
    (r ≫ i) hd j hCof hVF.isWeaklyContractible
  obtain ⟨c, hc, hcBase, hcTip⟩ := hs' ▸ hCone
  let square := isPullback_simplicialUndercategory_fullSubcategory P p
  let m := simplicialUndercategoryPostcomp p i
  let b₀ := j ≫ simplicialUndercategoryProjection s ≫ r
  have hbase : (simplicialRightConeDiagram.app V ≫ c) ≫ simplicialUndercategoryProjection p' = b₀ ≫ i := by
    simpa only [b₀, Category.assoc] using hcBase
  have ha : simplicialRightConeFunctor.map s ≫ d = a :=
    joinCommaOfCone_canonicalCone i (SSet.const y) p a hBase hTip
  have htip : simplicialRightConePoint.app V ≫ c = SSet.yonedaEquiv.symm x := by
    apply (simplicialUndercategoryHomEquiv p' Δ[0]).injective
    apply Subtype.ext
    rw [hcTip, ha]
    rfl
  exact ⟨V, hV, square.lift _ b₀ hbase, c, hVF, hc, (square.lift_fst _ _ _).symm, by
    change SSet.yonedaEquiv (simplicialRightConePoint.app V ≫ c) = x
    rw [htip, Equiv.apply_symm_apply]⟩

set_option backward.isDefEq.respectTransparency false in
private theorem accessible_of_small_compact_generators
    {A : SSet.{u}} [A.Quasicategory] {D : SSet.{u + 1}} [D.Quasicategory]
    {τ : Cardinal.{u}} (hτ : τ.IsRegular) (hD : HasSmallKappaFilteredColimits.{u + 1, u, u} D τ)
    (g : (SSet.uliftFunctor.{u + 1, u}).obj A ⟶ D) (hg : SimplicialMap.IsFullyFaithful g)
    (hCompact : ∀ x, IsSmallKappaCompact.{u + 1, u, u} (SSet.const (g.app (op ⦋0⦌) x)) τ)
    (hGen : GeneratesUnderSmallKappaFilteredColimits.{u, u, u + 1} g τ) :
    IsKappaAccessibleQuasicategory D τ := by
  let B := (SSet.uliftFunctor.{u + 1, u}).obj A
  let R := IndUniversalProperty.representables A hτ
  let : B.Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let : (R : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let j := IndUniversalProperty.toRepresentables (A := A) hτ
  have hj := IndUniversalProperty.categoricalEquivalences_toRepresentables (A := A) hτ
  obtain ⟨k, hjk, hkj⟩ := (SSet.categoricalEquivalences_iff_exists_inverse j).1 hj
  have hk := (SSet.categoricalEquivalences_iff_exists_inverse k).2 ⟨j, hkj, hjk⟩
  let m := j ≫ k
  have hm : categoricalEquivalences m := categoricalEquivalences.comp_mem _ _ hj hk
  obtain ⟨F, hF, hKan⟩ := IndUniversalProperty.exists_isPointwiseLeftKan hτ hD (k ≫ g)
  have hcont : PreservesSmallKappaFilteredColimits.{u + 1, u, u} F τ := by
    intro K _ hK c hc
    exact IndUniversalProperty.preservesSmallKappaFilteredColimits_of_isPointwiseLeftKan hτ hKan hK c hc
  have hf : printedIndYoneda A hτ ≫ F = m ≫ g := by
    rw [← IndUniversalProperty.toRepresentables_ι hτ, Category.assoc, hF, ← Category.assoc]
  have hm' := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hm
  have hff : SimplicialMap.IsFullyFaithful (printedIndYoneda A hτ ≫ F) := by
    rw [hf]
    apply (fullyFaithful_iff_geometric _).2
    intro x y
    rw [rightMappingSpaceMap_comp_book]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      ((fullyFaithful_iff_geometric _).1 ((isCategoricalEquivalence_iff_ff_essSurj m).1 hm').1 x y)
      ((fullyFaithful_iff_geometric _).1 hg _ _)
  have hc (x : B _⦋0⦌) : IsKappaCompactVertex.{u, u, u + 1} τ
      ((printedIndYoneda A hτ ≫ F).app (op ⦋0⦌) x) := by
    rw [hf]
    intro K _ hK c hCol
    let : K.Quasicategory := hK.1
    exact (isColimitDiagram_corepresentingSpaces_iff _ _).1 (hCompact _ hK c hCol)
  have hGen' : GeneratesUnderSmallKappaFilteredColimits.{u, u, u + 1} (printedIndYoneda A hτ ≫ F) τ := by
    intro P hRep hClosed hImage x
    apply hGen P hRep hClosed _ x
    intro y
    let : (SSet.mapHomotopyCategory m).IsEquivalence :=
      SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences hm
    obtain ⟨z, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := SSet.mapHomotopyCategory m)
      (SSet.HomotopyCategory.mk y)
    let z' := SSet.HomotopyCategory.objEquiv z
    have h := (eqToIso (congrArg (fun f : B ⟶ D ↦ SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) z')) hf)) ≪≫
      (SSet.mapHomotopyCategory g).mapIso e
    exact hRep ⟨h⟩ (hImage z')
  exact ⟨A, inferInstance, F, ((printedInd_equivalenceCriterion hτ F hD hcont).2.2
    ⟨hff, fun x ↦ hc (ULift.up x), hGen'⟩).categoricalEquivalences⟩

set_option backward.isDefEq.respectTransparency false in
private theorem pointUndercategory_accessible_at_compact_rank
    {C : SSet.{u + 1}} [C.Quasicategory] {κ τ : Cardinal.{u}}
    (hAcc : IsKappaAccessibleQuasicategory C κ) (hκ : κ.IsRegular) (hτ : τ.IsRegular)
    (hLt : κ < τ) (hSharp : HasSharpCardinalBound κ τ) (hSmall : HasSmallFixedVertexSimplices C)
    (x : C _⦋0⦌) (hx : IsSmallKappaCompact.{u + 1, u, u} (SSet.const x) τ) :
    IsKappaAccessibleQuasicategory (simplicialUndercategory (SSet.const x : Δ[0] ⟶ C)) τ := by
  obtain ⟨hC, hGen, B, hB, g, hg⟩ := hAcc.sharpRank_compactModel_and_generates hκ hτ hLt hSharp
  let : B.Quasicategory := hB
  let P : ObjectProperty C.HomotopyCategory := fun y ↦
    IsSmallKappaCompact.{u + 1, u, u} (SSet.const (SSet.HomotopyCategory.objEquiv y)) τ
  let Q := fullSubcategory C P
  let i := Q.ι
  let b : (Q : SSet.{u + 1}) _⦋0⦌ := ⟨x, (mem_fullSubcategory_obj_zero P x).2 hx⟩
  let p : (Δ[0] : SSet.{u + 1}) ⟶ Q := SSet.const b
  let p' := p ≫ i
  have hp' : p' = SSet.const x := SSet.const_comp b i
  have hCpty (z : (Δ[0] : SSet.{u + 1}) ⟶ Q) :
      IsSmallKappaCompact.{u + 1, u, u} (z ≫ i) τ := by
    let a := SSet.yonedaEquiv z
    have eq : z ≫ i = SSet.const a.val := by
      rw [← SSet.yonedaEquiv.symm_apply_apply z, SSet.yonedaEquiv_symm_zero, SSet.const_comp]
      rfl
    rw [eq]
    change P (SSet.HomotopyCategory.mk a.val)
    exact (mem_fullSubcategory_obj_zero P a.val).1 a.property
  let U := simplicialUndercategory p'
  let U₀ := simplicialUndercategory p
  let m := simplicialUndercategoryPostcomp p i
  let : U.Quasicategory := quasicategory_simplicialUndercategory p'
  let : U₀.Quasicategory := quasicategory_simplicialUndercategory p
  let : ((SSet.uliftFunctor.{u + 1, u}).obj B).Quasicategory := (quasicategory_ulift_iff B).2 hB
  let : FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{u + 1, u}).obj B) := fun d ↦
    small_of_injective (ULift.down_injective : Function.Injective (ULift.down : ULift.{u + 1} (B.obj d) → B.obj d))
  let : FunctorToTypes.Small.{u} (Δ[0] : SSet.{u + 1}) := fun t ↦ by
    let : Finite ((Δ[0] : SSet.{u + 1}).obj t) := Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
    infer_instance
  obtain ⟨V, hV, hVQ, j, hj⟩ := exists_small_comparison_undercategory g hg p
  let : FunctorToTypes.Small.{u} V := hV
  let : V.Quasicategory := hVQ
  let A : SSet.{u} := FunctorToTypes.shrink.{u} V
  let e := simplicialShrinkLiftIso V
  let : (SSet.uliftFunctor.{u + 1, u}.obj A).Quasicategory := by
    let : InnerFibration e.hom := (innerFibration_iff e.hom).2 (innerFibrations.of_isIso _)
    exact quasicategory_of_innerFibration e.hom
  let : A.Quasicategory := (quasicategory_ulift_iff A).1 inferInstance
  let j' := e.hom ≫ j
  have hj' : categoricalEquivalences j' := categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hj
  let f := j' ≫ m
  let square := isPullback_simplicialUndercategory_fullSubcategory P p
  have hm : SimplicialMap.IsFullyFaithful m := by
    let π := simplicialUndercategoryProjection p'
    let : InnerFibration π := ⟨fun _ _ _ ⟨k, _, hk⟩ ↦ isLeftFibration_simplicialUndercategoryProjection p' _ k hk⟩
    let : InnerFibration (pullback.snd π i) := (innerFibration_iff _).2
      (innerFibrations.of_isPullback (IsPullback.of_hasPullback π i) (mem_innerFibrations π))
    let : (pullback π i).Quasicategory := quasicategory_of_innerFibration (pullback.snd π i)
    change SimplicialMap.IsFullyFaithful (simplicialUndercategoryPostcomp p (fullSubcategory C P).ι)
    rw [← square.isoPullback_hom_fst]
    change SimplicialMap.IsFullyFaithful (square.isoPullback.hom ≫ pullback.fst π i)
    apply (fullyFaithful_iff_geometric _).2
    intro a b
    rw [rightMappingSpaceMap_comp_book]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      ((fullyFaithful_iff_geometric _).1
        ((isCategoricalEquivalence_iff_ff_essSurj _).1
          (.of_categoricalEquivalences _ (categoricalEquivalences.of_isIso _))).1 a b)
      ((fullyFaithful_iff_geometric _).1
        (isFullyFaithful_pullback_fst_of_innerFibration π i (isFullyFaithful_fullSubcategory_ι P)) _ _)
  have hf : SimplicialMap.IsFullyFaithful f := by
    apply (fullyFaithful_iff_geometric _).2
    intro a b
    rw [rightMappingSpaceMap_comp_book]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      ((fullyFaithful_iff_geometric _).1
        ((isCategoricalEquivalence_iff_ff_essSurj _).1 (.of_categoricalEquivalences _ hj')).1 a b)
      ((fullyFaithful_iff_geometric _).1 hm _ _)
  have hComp a : IsSmallKappaCompact.{u + 1, u, u} (SSet.const (f.app (op ⦋0⦌) a)) τ := by
    rw [← SSet.const_comp]
    change IsSmallKappaCompact.{u + 1, u, u} (SSet.const a ≫ j' ≫ m) τ
    rw [← Category.assoc]
    apply isSmallKappaCompact_pointUndercategory_of_projection hτ hC p' (hp'.symm ▸ hx)
    change IsSmallKappaCompact.{u + 1, u, u} ((SSet.const a ≫ j') ≫
      simplicialUndercategoryPostcomp p (fullSubcategory C P).ι ≫ simplicialUndercategoryProjection p') τ
    rw [square.w, ← Category.assoc]
    exact hCpty _
  have hGenerates : GeneratesUnderSmallKappaFilteredColimits.{u, u, u + 1} f τ := by
    intro S hRep hClosed hImage y
    obtain ⟨L, hL, d, c, hFilter, hCol, hBase, hTip⟩ :=
      pointUndercategory_generation hC hSmall P hCpty g hg hGen p y
    let : FunctorToTypes.Small.{u} L := hL
    rw [← hTip]
    apply hClosed hFilter c hCol
    intro t
    rw [hBase]
    let : (SSet.mapHomotopyCategory j').IsEquivalence :=
      SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences hj'
    obtain ⟨z, ⟨iso⟩⟩ := Functor.EssSurj.mem_essImage (F := SSet.mapHomotopyCategory j')
      (SSet.HomotopyCategory.mk (d.app (op ⦋0⦌) t))
    exact hRep ⟨(SSet.mapHomotopyCategory m).mapIso iso⟩ (hImage (SSet.HomotopyCategory.objEquiv z))
  exact hp' ▸ accessible_of_small_compact_generators hτ (smallFilteredColimits_undercategory hC p') f hf hComp hGenerates

private theorem pointUndercategory_exists_accessibility_rank
    {C : SSet.{u + 1}} [C.Quasicategory] {κ : Cardinal.{u}}
    (hAcc : IsKappaAccessibleQuasicategory C κ) (hκ : κ.IsRegular)
    (hSmall : HasSmallFixedVertexSimplices C) (x : C _⦋0⦌) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧
      IsKappaAccessibleQuasicategory (simplicialUndercategory (SSet.const x : Δ[0] ⟶ C)) τ := by
  let : FunctorToTypes.Small.{u} (Δ[0] : SSet.{u + 1}) := fun t ↦ by
    let : Finite ((Δ[0] : SSet.{u + 1}).obj t) := Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
    infer_instance
  obtain ⟨κ', hκ', hlt, hsharp, _⟩ := exists_sharpCardinalForSmallShape (Δ[0] : SSet.{u + 1}) hκ
  obtain ⟨_, hGen, _⟩ := hAcc.sharpRank_compactModel_and_generates hκ hκ' hlt hsharp
  let hAcc' := hAcc.of_sharpRank hκ hκ' hlt hsharp
  obtain ⟨J, hJSmall, d, c, _, hc, hbase, htip⟩ := hGen x
  let : FunctorToTypes.Small.{u} J := hJSmall
  obtain ⟨τ, hτ, hlt', hsharp', hJ⟩ := exists_sharpCardinalForSmallShape J hκ'
  obtain ⟨hC, _, _⟩ := hAcc'.sharpRank_compactModel_and_generates hκ' hτ hlt' hsharp'
  have hx : IsSmallKappaCompact.{u + 1, u, u} (SSet.const x) τ := by
    rw [← htip]
    apply isSmallKappaCompact_colimitConePoint hτ hC hJ c hc
    intro a
    rw [hbase, ← Category.assoc, SSet.const_comp]
    let b := d.app (op ⦋0⦌) a
    let P : ObjectProperty C.HomotopyCategory := fun y ↦
      IsSmallKappaCompact.{u + 1, u, u} (SSet.const (SSet.HomotopyCategory.objEquiv y)) κ'
    have hb : IsSmallKappaCompact.{u + 1, u, u} (SSet.const b.val) κ' :=
      (mem_fullSubcategory_obj_zero P b.val).1 b.property
    intro L _ hL c' hc'
    exact hb (hL.of_le hκ' hlt'.le) c' hc'
  exact ⟨τ, hτ, pointUndercategory_accessible_at_compact_rank hAcc' hκ' hτ hlt' hsharp' hSmall x hx⟩

private theorem categoricalEquivalences_of_trivialKan {X Y : SSet.{w}} {f : X ⟶ Y}
    (h : trivialKanFibrations f) : categoricalEquivalences f := by
  apply categoricalEquivalence_of_rlp_monomorphisms
  exact trivialKanFibrations_eq_rlp_monomorphisms ▸ h

private theorem exists_inverse_categoricalEquivalence {X Y : SSet.{w}} [X.Quasicategory]
    [Y.Quasicategory] (f : X ⟶ Y) (hf : categoricalEquivalences f) :
    ∃ g : Y ⟶ X, categoricalEquivalences g := by
  obtain ⟨g, hfg, hgf⟩ := (SSet.categoricalEquivalences_iff_exists_inverse f).1 hf
  exact ⟨g, (SSet.categoricalEquivalences_iff_exists_inverse g).2 ⟨f, hgf, hfg⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem pointUndercategory_lifted_ind_accessibility
    {A : SSet.{u}} [A.Quasicategory] {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (e : (SSet.uliftFunctor.{w, u + 1}).obj (indObjects A κ : SSet.{u + 1}) ⟶ C)
    (he : categoricalEquivalences e) (x : (Δ[0] : SSet.{max (u + 1) w}) ⟶ C) :
    ∃ (τ : Cardinal.{u}) (_ : τ.IsRegular) (B : SSet.{u}) (_ : B.Quasicategory)
      (F : (SSet.uliftFunctor.{w, u + 1}).obj (indObjects B τ : SSet.{u + 1}) ⟶
        simplicialUndercategory x), categoricalEquivalences F := by
  let D := (indObjects A κ : SSet.{u + 1})
  let U := SSet.uliftFunctor.{w, u + 1}
  let : D.Quasicategory := fullSubcategory_quasicategory _
  let : (U.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  let O := (SSet.uliftFunctor.{u + 1, u}).obj A.op
  let : FunctorToTypes.Small.{u} O := fun d ↦ inferInstanceAs (Small.{u} (ULift.{u + 1} (A.op.obj d)))
  have hSmall : HasSmallFixedVertexSimplices D :=
    hasSmallFixedVertexSimplices_of_monoToPresheaves (O := O) (indObjects A κ).ι
  let hAcc : IsKappaAccessibleQuasicategory D κ := ⟨A, inferInstance, 𝟙 D, categoricalEquivalences.id_mem _⟩
  obtain ⟨g, hg⟩ := exists_inverse_categoricalEquivalence e he
  let p := x ≫ g
  let eq := uliftStdMapEquiv.{u + 1, w} ⦋0⦌ D
  let y : (Δ[0] : SSet.{u + 1}) ⟶ D := eq.symm p
  let b := SSet.yonedaEquiv y
  have hy : SSet.const b = y :=
    (SSet.yonedaEquiv_symm_zero b).symm.trans (SSet.yonedaEquiv.symm_apply_apply y)
  have hRank := pointUndercategory_exists_accessibility_rank hAcc hκ hSmall b
  obtain ⟨τ, hτ, B, hB, f, hf⟩ := hy ▸ hRank
  let m := simplicialUndercategoryPostcomp x g
  have hm : categoricalEquivalences m := categoricalEquivalences_simplicialUndercategoryChange x g hg
  let : (simplicialUndercategory x).Quasicategory := quasicategory_simplicialUndercategory x
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  obtain ⟨n, hn⟩ := exists_inverse_categoricalEquivalence m hm
  let a := (uliftStdIso.{u + 1, w} ⦋0⦌).inv
  have hp : a ≫ U.map y = p := by
    rw [← uliftStdMapEquiv_apply]
    exact eq.apply_symm_apply p
  let iso : U.obj (simplicialUndercategory y) ≅ simplicialUndercategory p :=
    U.mapIso (simplicialUndercategoryIsoShared y) ≪≫ uliftJoinExtensionsIso y ≪≫
    (simplicialUndercategoryIsoShared (U.map y)).symm ≪≫
    (simplicialUndercategoryIsoOfIso (uliftStdIso.{u + 1, w} ⦋0⦌).symm (U.map y)).symm ≪≫
    eqToIso (congrArg simplicialUndercategory hp)
  refine ⟨τ, hτ, B, hB, U.map f ≫ iso.hom ≫ n, ?_⟩
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_uliftFunctor_map hf)
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hn)

set_option backward.isDefEq.respectTransparency false in
/-- HTT Proposition 5.5.3.11. The literal undercategory of the original fixed-small
diagram in a presentable quasicategory is presentable at the same smallness bound. -/
theorem isPresentableQuasicategory_simplicialUndercategory
    {K C : SSet.{max (u + 1) w}} [FunctorToTypes.Small.{u} K]
    (hC : IsPresentableQuasicategory.{u, w} C) (p : K ⟶ C) :
    IsPresentableQuasicategory.{u, w} (simplicialUndercategory p) := by
  obtain ⟨hCQ, ⟨κ, hκ, A, hA, e, he⟩, hColim⟩ := hC
  let : C.Quasicategory := hCQ
  let : A.Quasicategory := hA
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  refine ⟨inferInstance, ?_, hColim.simplicialUndercategory p⟩
  obtain ⟨c, hc, hCol⟩ := hColim K p
  let x := simplicialRightConePoint.app K ≫ c
  let m : simplicialUndercategory c ⟶ simplicialUndercategory x := (colimitUndercategoryToApex c).left
  let : (simplicialUndercategory c).Quasicategory := quasicategory_simplicialUndercategory c
  let : (simplicialUndercategory x).Quasicategory := quasicategory_simplicialUndercategory x
  obtain ⟨n, hn⟩ := exists_inverse_categoricalEquivalence m
    (categoricalEquivalences_of_trivialKan (trivialKanFibrations_colimitUndercategoryToApex c))
  obtain ⟨τ, hτ, B, hB, F, hF⟩ := pointUndercategory_lifted_ind_accessibility hκ e he x
  let q : simplicialUndercategory c ⟶ simplicialUndercategory (simplicialRightConeDiagram.app K ≫ c) :=
    (colimitUndercategoryToDiagram c).left
  have hq := categoricalEquivalences_of_trivialKan (trivialKanFibrations_colimitUndercategoryToDiagram c hCol)
  refine ⟨τ, hτ, B, hB, F ≫ n ≫ q ≫ eqToHom (congrArg simplicialUndercategory hc), ?_⟩
  exact categoricalEquivalences.comp_mem _ _ hF (categoricalEquivalences.comp_mem _ _ hn
    (categoricalEquivalences.comp_mem _ _ hq (categoricalEquivalences.of_isIso _)))

end HigherToposTheory
