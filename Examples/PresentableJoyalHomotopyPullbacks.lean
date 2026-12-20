module

import HigherToposTheory.Chapter5.PresentableJoyalHomotopyPullbacks
import HigherToposTheory.Chapter6.ZeroTopoiLocales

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

private theorem preservesSmallColimits_toPoint : PreservesSmallColimits.{0, 2} p := by
  intro K _ c _
  let d := simplicialRightConeDiagram.app K ≫ (c ≫ p)
  change IsInitial (simplicialUndercategory d) _
  refine isInitial_iff_boundary.2 fun n f _ ↦
    ⟨(simplicialUndercategoryHomEquiv d _).symm ⟨terminal.from _, terminal.hom_ext _ _⟩, ?_⟩
  exact (simplicialUndercategoryHomEquiv d _).injective (Subtype.ext (terminal.hom_ext _ _))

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

end

end HigherToposTheory.Examples.PresentableJoyalHomotopyPullbacks
