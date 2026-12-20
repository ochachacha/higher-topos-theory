module

import HigherToposTheory.Chapter1.GeometricRealizationUniverse
import HigherToposTheory.Chapter5.PresentableJoyalHomotopyPullbacks
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import LeanFormalizations.Quasicategories.CategoricalEquivalences
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.PresheafAmbient (PreservesSmallColimits)
open LeanFormalizations.Quasicategories (IsInitial isInitial_iff_boundary)
open scoped Simplicial

namespace HigherToposTheory.Examples.PresentableJoyalHomotopyPullbacks

noncomputable section

private abbrev I : SSet.{2} := Δ[1]
private abbrev U := ULift.{2} (Fin 2)
private abbrev X := nerve U
private abbrev P := X ⨯ X
private abbrev a : P ⟶ X := prod.fst
private abbrev b : P ⟶ X := prod.snd
private abbrev p : X ⟶ ⊤_ SSet.{2} := terminal.from X

private def edge : X.Edge (nerveEquiv.symm (ULift.up 0 : U)) (nerveEquiv.symm (ULift.up 1 : U)) :=
  nerve.edgeMk (homOfLE (by decide))

private abbrev forward : I ⟶ X := SSet.yonedaEquiv.symm edge.edge
private abbrev diagonal : I ⟶ P := prod.lift forward forward
private abbrev swap : P ⟶ P := prod.lift b a

private theorem forward_endpoints_ne :
    SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ forward) ≠
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ forward) := by
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, edge.src_eq,
    stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, edge.tgt_eq]
  exact fun h ↦ (by decide : (ULift.up 0 : U) ≠ ULift.up 1) (nerveEquiv.symm.injective h)

private theorem hasSmallColimitsX : HasSmallColimitsIn.{0, 2} X := by
  have h : HasSmallColimits X := hasSmallColimits_nerve_iff.2 (fun s ↦ by
    by_cases hs : (ULift.up 1 : U) ∈ s
    · refine ⟨ULift.up 1, fun x _ ↦ ?_, fun _ hx ↦ hx hs⟩
      change x.down ≤ 1
      exact Fin.le_last x.down
    · refine ⟨ULift.up 0, fun x hx ↦ ?_, fun x _ ↦ Fin.zero_le x.down⟩
      change x.down ≤ 0
      have hzero : x.down = 0 := by
        have hne : x.down ≠ 1 := fun h ↦ hs (by simpa only [← h, ULift.up_down] using hx)
        omega
      rw [hzero])
  exact fun K _ d ↦ h K d

private theorem colimit_of_isTerminal {K T : SSet.{2}} (hT : IsTerminal T)
    (c : simplicialRightCone K ⟶ T) : IsColimitDiagram c := by
  let d := simplicialRightConeDiagram.app K ≫ c
  change IsInitial (simplicialUndercategory d) _
  refine isInitial_iff_boundary.2 fun n f _ ↦
    ⟨(simplicialUndercategoryHomEquiv d _).symm ⟨hT.from _, hT.hom_ext _ _⟩, ?_⟩
  exact (simplicialUndercategoryHomEquiv d _).injective (Subtype.ext (hT.hom_ext _ _))

private theorem preservesSmallColimits_toPoint : PreservesSmallColimits.{0, 2} p :=
  fun {_} [_] c _ ↦ colimit_of_isTerminal terminalIsTerminal (c ≫ p)

/-- The actual diagonal diagram and a separately supplied cone, with smallness in universe
zero and the square in universe two. The test for the original swap uses both projections. -/
example :
    PreservesSmallColimits.{0, 2} swap ∧
    (∃ c : simplicialRightCone I ⟶ P, simplicialRightConeDiagram.app I ≫ c = diagonal ∧
      IsColimitDiagram c ∧ IsColimitDiagram (c ≫ a) ∧ IsColimitDiagram (c ≫ b)) ∧
    (∃ c : simplicialRightCone I ⟶ X, simplicialRightConeDiagram.app I ≫ c = forward ∧
      IsColimitDiagram (prod.lift c c : simplicialRightCone I ⟶ P)) ∧
    ∀ r ∈ ({a, b} : Set (P ⟶ X)),
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ diagonal ≫ r) ≠
        SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ diagonal ≫ r) := by
  let : FunctorToTypes.Small.{0} I := fun _ ↦ small_of_injective stdSimplex.objEquiv.injective
  let : (⊤_ SSet.{2}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 (⊤_ SSet.{2})) terminalIsTerminal).2
      ⟨innerFibrations.of_isIso _⟩
  have hp : categoricalFibrations p := (quasicategory_iff_categoricalFibrations_terminal_from X).1
    inferInstance
  have pb : IsPullback a b p p := IsPullback.of_hasBinaryProduct' X X
  let : InnerFibration b := ((quasicategoryIsofibrations_iff b).1
    (categoricalFibrations_le_quasicategoryIsofibrations b
      (categoricalFibrations.of_isPullback pb hp))).1
  let : P.Quasicategory := quasicategory_of_innerFibration b
  let sq := IsJoyalHomotopyCartesian.of_isPullback pb hp
  have h := sq.smallColimitDiagrams hasSmallColimitsX hasSmallColimitsX
    preservesSmallColimits_toPoint preservesSmallColimits_toPoint diagonal
  obtain ⟨_, ha, hb⟩ := sq.hasSmallColimits_and_preservesProjections hasSmallColimitsX
    hasSmallColimitsX preservesSmallColimits_toPoint preservesSmallColimits_toPoint
  refine ⟨(sq.preservesSmallColimits_iff hasSmallColimitsX hasSmallColimitsX
    preservesSmallColimits_toPoint preservesSmallColimits_toPoint swap).2 ?_, h.2, ?_, ?_⟩
  · have hsa : swap ≫ a = b := prod.lift_fst _ _
    have hsb : swap ≫ b = a := prod.lift_snd _ _
    rw [hsa, hsb]
    exact ⟨hb, ha⟩
  · obtain ⟨c, hc, hcolim⟩ := exists_isColimitDiagram_stdSimplex 1 forward
    change simplicialRightConeDiagram.app I ≫ c = forward at hc
    let d : simplicialRightCone I ⟶ P := prod.lift c c
    have hda : d ≫ a = c := prod.lift_fst _ _
    have hdb : d ≫ b = c := prod.lift_snd _ _
    refine ⟨c, hc, (h.1 d ?_).2 ?_⟩
    · apply prod.hom_ext
      · change (simplicialRightConeDiagram.app I ≫ d) ≫ a = diagonal ≫ a
        rwa [Category.assoc, hda, prod.lift_fst]
      · change (simplicialRightConeDiagram.app I ≫ d) ≫ b = diagonal ≫ b
        rwa [Category.assoc, hdb, prod.lift_snd]
    · exact ⟨(congrArg (IsColimitDiagram (K := I)) hda).mpr hcolim,
        (congrArg (IsColimitDiagram (K := I)) hdb).mpr hcolim⟩
  · intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with (rfl | rfl)
    · simpa only [diagonal, a, prod.lift_fst] using forward_endpoints_ne
    · simpa only [diagonal, b, prod.lift_snd] using forward_endpoints_ne

private abbrev point : SSet.{2} := Δ[0]

private instance : point.KanComplex :=
  LeanFormalizations.Quasicategories.kanComplex_standardPoint

private theorem point_presentable : IsPresentableQuasicategory.{0, 2} point := by
  let R : ObjectProperty point.HomotopyCategory := fun _ ↦ True
  let Q := fullSubcategory point R
  let : FunctorToTypes.Small.{0} point := fun _ ↦ small_of_injective stdSimplex.objEquiv.injective
  have hQ : Q = ⊤ := top_le_iff.mp fun _ _ _ ↦ fun _ ↦ trivial
  let e : (Q : SSet.{2}) ≅ point :=
    eqToIso (congrArg (fun S : point.Subcomplex ↦ (S : SSet.{2})) hQ) ≪≫ Subcomplex.topIso point
  have hcol : HasSmallColimitsIn.{0, 2} point := fun K _ d ↦
    ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _,
      colimit_of_isTerminal stdSimplex.isTerminalObj₀ _⟩
  refine ⟨inferInstance, ⟨Cardinal.aleph0, Cardinal.isRegular_aleph0, ?_⟩, hcol⟩
  change IsKappaAccessibleQuasicategoryInAmbient.{0, 0, 2} point Cardinal.aleph0
  apply ((isKappaAccessibleQuasicategory_tfae_in_ambient.{0, 0, 2} point
    Cardinal.isRegular_aleph0).out 3 1).1
  refine ⟨fun {_} [_] _ d ↦ hcol _ d, R, ⟨point, inferInstance, inferInstance, e.inv,
    categoricalEquivalences.of_isIso _⟩, ?_, ?_⟩
  · intro x K _ hK c _
    let L := SSet.uliftFunctor.{3, 2}
    have hT : IsTerminal (L.obj point) :=
      stdSimplex.isTerminalObj₀.ofIso (LeanFormalizations.Quasicategories.uliftStdIso.{2, 3} ⦋0⦌).symm
    let z := SSet.yonedaEquiv (liftCorepresentingPoint (𝟙 point))
    have he : liftCorepresentingCone c = SSet.const z := hT.hom_ext _ _
    let f := corepresentingSpaces (SSet.const x.val)
    have hf : liftCorepresentingCone c ≫ f = SSet.const (f.app (op ⦋0⦌) z) :=
      (congrArg (· ≫ f) he).trans (SSet.const_comp z f)
    exact hf.symm ▸ isColimitDiagram_const_of_isWeaklyContractible
      ((isWeaklyContractible_ulift_iff.{2, 3} K).2 hK.isWeaklyContractible) _
  · intro S _ _ h y
    exact h ⟨y, fun _ ↦ trivial⟩

private abbrev J : SSet.{2} := coherentIso
private abbrev toPoint : J ⟶ point := stdSimplex.isTerminalObj₀.from J
private abbrev product := J ⨯ J
private abbrev first : product ⟶ J := prod.fst
private abbrev second : product ⟶ J := prod.snd
private abbrev flip : product ⟶ product := prod.lift second first
private abbrev isoEdge : I ⟶ J := SSet.yonedaEquiv.symm coherentIso.hom.edge
private abbrev inverseIsoEdge : I ⟶ J := SSet.yonedaEquiv.symm coherentIso.inv.edge
private abbrev walkingIsoDiagram : I ⟶ product := prod.lift isoEdge inverseIsoEdge

private theorem walkingIso_vertices_ne : coherentIso.x₀.{2} ≠ coherentIso.x₁ := by
  intro h
  exact Bool.false_ne_true (congrArg (fun x ↦ WalkingIso.equivBool (nerveEquiv x)) h)

/-- The walking isomorphism gives a presentable square with a diagram that runs in opposite
directions under the two actual projections. The original swap preserves small
colimits by the two-projection criterion. -/
example : IsPresentableQuasicategory.{0, 2} product ∧
    PreservesSmallColimits.{0, 2} flip ∧
    ∃ c : simplicialRightCone I ⟶ product, simplicialRightConeDiagram.app I ≫ c = walkingIsoDiagram ∧
      IsColimitDiagram c ∧ IsColimitDiagram (c ≫ first) ∧ IsColimitDiagram (c ≫ second) ∧
      ∀ r ∈ ({first, second} : Set (product ⟶ J)),
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ walkingIsoDiagram ≫ r) ≠
          SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ walkingIsoDiagram ≫ r) := by
  let : FunctorToTypes.Small.{0} I := fun _ ↦ small_of_injective stdSimplex.objEquiv.injective
  have hi := coherentIso.categoricalEquivalence_sourceInclusion.{2}
  have hp : categoricalEquivalences toPoint := by
    apply categoricalEquivalences.of_precomp _ _ hi
    rw [stdSimplex.isTerminalObj₀.hom_ext
      (coherentIso.sourceInclusion ≫ toPoint) (𝟙 point)]
    exact categoricalEquivalences.id_mem _
  have hpCol : PreservesSmallColimits.{0, 2} toPoint := fun {_} [_] c _ ↦
    colimit_of_isTerminal stdSimplex.isTerminalObj₀ (c ≫ toPoint)
  have hJ : IsPresentableQuasicategory.{0, 2} J := by
    obtain ⟨_, ⟨κ, hκ, A, hA, e, he⟩, _⟩ := point_presentable
    refine ⟨inferInstance, ⟨κ, hκ, A, hA, e ≫ coherentIso.sourceInclusion,
      categoricalEquivalences.comp_mem _ _ he hi⟩, fun K _ d ↦ ?_⟩
    let j := simplicialRightConeDiagram.app K
    have hj : Mono j := LeanFormalizations.Quasicategories.mono_rightConeInclusion K
    let : HasLiftingProperty j (terminal.from J) := coherentIso.rlp_terminal_from j hj
    let s : CommSq d j (terminal.from J) (terminal.from _) :=
      ⟨terminal.hom_ext _ _⟩
    exact ⟨s.lift, s.fac_left, (isColimitDiagram_comp_iff_of_categoricalEquivalences hp s.lift).1
      (colimit_of_isTerminal stdSimplex.isTerminalObj₀ _)⟩
  have hfib : categoricalFibrations toPoint := by
    let e := terminalIsTerminal.uniqueUpToIso (stdSimplex.isTerminalObj₀ : IsTerminal point)
    rw [show toPoint = terminal.from J ≫ e.hom from stdSimplex.isTerminalObj₀.hom_ext _ _]
    exact categoricalFibrations.comp_mem _ _
      ((quasicategory_iff_categoricalFibrations_terminal_from J).1 inferInstance)
      (categoricalFibrations.of_isIso _)
  have pb : IsPullback first second toPoint toPoint :=
    IsPullback.of_isLimit' ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
      (PullbackCone.IsLimit.mk _ (fun s ↦ prod.lift s.fst s.snd)
        (fun _ ↦ prod.lift_fst _ _) (fun _ ↦ prod.lift_snd _ _)
        (fun _ _ ha hb ↦ prod.hom_ext (ha.trans (prod.lift_fst _ _).symm)
          (hb.trans (prod.lift_snd _ _).symm)))
  let : InnerFibration second := ((quasicategoryIsofibrations_iff second).1
    (categoricalFibrations_le_quasicategoryIsofibrations second
      (categoricalFibrations.of_isPullback pb hfib))).1
  let : product.Quasicategory := quasicategory_of_innerFibration second
  let sq := IsJoyalHomotopyCartesian.of_isPullback pb hfib
  obtain ⟨hP, hBoth, ha, hb⟩ := sq.presentability hJ hJ point_presentable hpCol hpCol
  have hflip : PreservesSmallColimits.{0, 2} flip := (hBoth hP flip).2 (by
    rw [show flip ≫ first = second from prod.lift_fst _ _,
      show flip ≫ second = first from prod.lift_snd _ _]
    exact ⟨hb, ha⟩)
  obtain ⟨c, hc, hCol⟩ := hP.2.2 I walkingIsoDiagram
  refine ⟨hP, hflip, c, hc, hCol, ha c hCol, hb c hCol, ?_⟩
  intro r hr
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with (rfl | rfl)
  · simpa only [walkingIsoDiagram, first, prod.lift_fst, isoEdge, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, coherentIso.hom.src_eq, coherentIso.hom.tgt_eq] using walkingIso_vertices_ne
  · simpa only [walkingIsoDiagram, second, prod.lift_snd, inverseIsoEdge, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, coherentIso.inv.src_eq, coherentIso.inv.tgt_eq] using walkingIso_vertices_ne.symm

end

end HigherToposTheory.Examples.PresentableJoyalHomotopyPullbacks
