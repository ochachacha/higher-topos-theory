module

import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.CompactObjectsHomotopyPullbacks
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
The diagonal in the product of two walking isomorphisms has colimits
computed by its two original projections. Both legs of the diagram see the
nonconstant diagonal, and the mapping diagrams use the original source vertex.
-/

open CategoryTheory Limits MorphismProperty SSet HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen
attribute [local instance] simplicialGeometricModelCategory

noncomputable section

private abbrev Point := (Δ[0] : SSet.{0})
private abbrev I := coherentIso.{0}
private abbrev P := I ⨯ I
private abbrev a : P ⟶ I := prod.fst
private abbrev b : P ⟶ I := prod.snd
private abbrev p : I ⟶ Point := stdSimplex.isTerminalObj₀.from _
private abbrev diagonal : I ⟶ P := prod.lift (𝟙 I) (𝟙 I)

private local instance : Point.Quasicategory :=
  (quasicategory_iff_of_isTerminal (𝟙 Point) stdSimplex.isTerminalObj₀).2
    ⟨innerFibrations.of_isIso _⟩

private theorem allPointConesColimit {K : SSet.{0}} (c : simplicialRightCone K ⟶ Point) :
    IsColimitDiagram c := by
  let d := simplicialJoinInl K Δ[0] ≫ c
  let v := (simplicialUndercategoryVertexEquiv d).symm ⟨c, rfl⟩
  change IsInfinityColimit d v
  apply (isInfinityColimit_iff_trivialKanFibrations d v).2
  have terminalSlice {L D : SSet.{0}} (f : L ⟶ D) (hD : IsTerminal D) :
      IsTerminal (simplicialUndercategory f) :=
    IsTerminal.ofUniqueHom
      (fun T ↦ (simplicialUndercategoryHomEquiv f T).symm ⟨hD.from _, hD.hom_ext _ _⟩)
      (fun T h ↦ (simplicialUndercategoryHomEquiv f T).injective
        (Subtype.ext (hD.hom_ext _ _)))
  let h := terminalSlice d stdSimplex.isTerminalObj₀
  let r := simplicialUndercategoryProjection (SSet.const v : Point ⟶ simplicialUndercategory d)
  let : IsIso r := isIso_of_isTerminal (terminalSlice _ h) h r
  exact trivialKanFibrations.of_isIso r

private theorem collapseEquivalence : categoricalEquivalences p := by
  apply categoricalEquivalences.of_precomp coherentIso.sourceInclusion p
    coherentIso.categoricalEquivalence_sourceInclusion
  rw [stdSimplex.isTerminalObj₀.hom_ext (coherentIso.sourceInclusion ≫ p) (𝟙 _)]
  exact categoricalEquivalences.id_mem _

private theorem continuousCollapse {κ : Cardinal.{1}} (hκ : κ.IsRegular) :
    IsKappaContinuous p κ where
  domain := ⟨inferInstance, hκ, fun {K} _ f ↦ by
    have hp := coherentIso.rlp_terminal_from
    let r : I ⟶ ⊤_ SSet.{0} := terminal.from _
    let j := simplicialRightConeDiagram.app K
    have hj : Mono j := (LeanFormalizations.Quasicategories.isPullback_simplicialJoinInl_color K (Δ[0] : SSet.{0})).mono_fst_of_mono
    let t : CommSq f j r (terminal.from _) := ⟨terminal.hom_ext _ _⟩
    let : HasLiftingProperty j r := hp j hj
    exact ⟨t.lift, t.fac_left,
      (isColimitDiagram_comp_iff_of_categoricalEquivalences collapseEquivalence _).1
        (allPointConesColimit _)⟩⟩
  codomain := inferInstance
  preserves_colimit _ c _ := allPointConesColimit (c ≫ p)

private abbrev x : Point ⟶ P := coherentIso.sourceInclusion ≫ diagonal

example :
    ∃ c : simplicialRightCone I ⟶ P, simplicialRightConeDiagram.app I ≫ c = diagonal ∧
      IsColimitDiagram c ∧ IsColimitDiagram (c ≫ a) ∧ IsColimitDiagram (c ≫ b) ∧
      IsHomotopyPullback (CommSq.mk (congrArg Over.Hom.left
        (corepresentingLeftFibration_commSq (x := x)
          (c := simplicialRightConePoint.app I ≫ c) rfl rfl
          (stdSimplex.isTerminalObj₀.hom_ext _ _) rfl rfl rfl
          (stdSimplex.isTerminalObj₀.hom_ext _ _) rfl
          (CommSq.mk (stdSimplex.isTerminalObj₀.hom_ext (a ≫ p) (b ≫ p)))).w)) := by
  let sq : IsPullback a b p p := IsPullback.of_hasBinaryProduct' I I |>.of_iso'
    (.refl _) (.refl _) (.refl _) (stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal)
    (by simp) (by simp) (terminal.hom_ext _ _)
    (terminal.hom_ext _ _)
  have hp : categoricalFibrations p := by
    let e := terminalIsTerminal.uniqueUpToIso (C := SSet.{0}) stdSimplex.isTerminalObj₀
    rw [← stdSimplex.isTerminalObj₀.hom_ext (terminal.from I ≫ e.hom) p]
    exact categoricalFibrations.comp_mem _ _
      ((quasicategory_iff_categoricalFibrations_terminal_from I).1 inferInstance)
      (categoricalFibrations.of_isIso _)
  let : InnerFibration b := ((quasicategoryIsofibrations_iff b).1
    (categoricalFibrations_le_quasicategoryIsofibrations b
      (categoricalFibrations.of_isPullback sq hp))).1
  let : P.Quasicategory := quasicategory_of_innerFibration b
  have h := (isJoyalHomotopyCartesian_iff_isJoyalHomotopyPullback sq.toCommSq).1
    (IsJoyalHomotopyCartesian.of_isPullback sq hp)
  have hκ : Cardinal.aleph0.{1}.IsRegular := Cardinal.isRegular_aleph0
  obtain ⟨ha, hb⟩ := h.kappaContinuous_projections sq.toCommSq
    (continuousCollapse hκ) (continuousCollapse hκ)
  have hI : IsKappaFiltered I Cardinal.aleph0.{1} :=
    (isKappaFiltered_iff_of_categoricalEquivalence collapseEquivalence).2 (by
      exact ⟨inferInstance, hκ, fun {_} _ _ ↦
        ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩)
  obtain ⟨c, hc, hcol⟩ := ha.domain.exists_colimit hI diagonal
  exact ⟨c, hc, hcol, ha.preserves_colimit hI c hcol, hb.preserves_colimit hI c hcol,
    ((isJoyalHomotopyCartesian_iff_isJoyalHomotopyPullback sq.toCommSq).2 h).corepresentingLeftFibrationAtVertex x c (simplicialRightConePoint.app I)⟩
