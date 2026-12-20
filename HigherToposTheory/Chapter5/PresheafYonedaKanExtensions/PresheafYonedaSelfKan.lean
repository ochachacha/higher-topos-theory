module

public import HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.TerminalFromIdentityColimit

public import HigherToposTheory.Chapter5.AdjointKanExtension
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.PresheafRestrictionYoneda
public import HigherToposTheory.Chapter5.LocallySmallQuasicategories
import LeanFormalizations.Quasicategories.CategoricalPushoutSpanEquivalences
import LeanFormalizations.Quasicategories.CategoricalProducts
import HigherToposTheory.Chapter4.LeftKanFactorizationCocartesian
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter2.CocartesianEdges
import HigherToposTheory.Chapter4.PointwiseKanExtensionTransitivity
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter2.CartesianBaseChangeEquivalence
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import all HigherToposTheory.Chapter2.InfinityColimits
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks
import HigherToposTheory.Chapter5.AdjunctionIntervalMappingProjection
import all HigherToposTheory.Chapter5.AdjointKanExtension
import all HigherToposTheory.Chapter4.PointwiseKanExtensionTransitivity
import all HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences
import all HigherToposTheory.Chapter5.QuasicategoryAdjunction
import all HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import all HigherToposTheory.Chapter4.FullSubcategoryComma

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

namespace LeftExtensionCylinder

variable {A B C : SSet.{u}}

/-- Change the source of an actual left extension cylinder. -/
def changeSource (a : A ⟶ B) (f : B ⟶ C) :
    LeftExtensionCylinder (a ≫ f) ⟶ LeftExtensionCylinder f :=
  pushout.map SSet.ι₁ (a ≫ f) SSet.ι₁ f (a ▷ (Δ[1] : SSet.{u})) (𝟙 C) a
    (by rw [SSet.ι₁_comp]) (Category.comp_id _)

@[reassoc (attr := simp)]
theorem prismIn_changeSource (a : A ⟶ B) (f : B ⟶ C) :
    prismIn (a ≫ f) ≫ changeSource a f = (a ▷ (Δ[1] : SSet.{u})) ≫ prismIn f :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem targetIn_changeSource (a : A ⟶ B) (f : B ⟶ C) :
    targetIn (a ≫ f) ≫ changeSource a f = targetIn f :=
  (pushout.inr_desc _ _ _).trans (Category.id_comp _)

@[reassoc (attr := simp)]
theorem sourceIn_changeSource (a : A ⟶ B) (f : B ⟶ C) :
    sourceIn (a ≫ f) ≫ changeSource a f = a ≫ sourceIn f := by
  simp only [sourceIn, Category.assoc, prismIn_changeSource, ← SSet.ι₀_comp_assoc]

@[reassoc (attr := simp)]
theorem changeSource_projection (a : A ⟶ B) (f : B ⟶ C) :
    changeSource a f ≫ projection f = projection (a ≫ f) := by
  apply (isPushout (a ≫ f)).hom_ext
  · rw [prismIn_changeSource_assoc, prismIn_projection, prismIn_projection,
      CartesianMonoidalCategory.whiskerRight_snd]
  · simp only [targetIn_changeSource_assoc, targetIn_projection]

/-- The change-of-source map uses the actual two cylinder attaching maps. -/
theorem categoricalEquivalences_changeSource (a : A ⟶ B) (f : B ⟶ C)
    (ha : categoricalEquivalences a) : categoricalEquivalences (changeSource a f) := by
  let : Mono (SSet.ι₁ : A ⟶ A ⊗ (Δ[1] : SSet.{u})) := mono_of_mono_fac (SSet.ι₁_fst A)
  let : Mono (SSet.ι₁ : B ⟶ B ⊗ (Δ[1] : SSet.{u})) := mono_of_mono_fac (SSet.ι₁_fst B)
  unfold changeSource
  exact categoricalEquivalences_pushout_map_of_mono_left _ _ _ _ _ _ _ _ _ ha
    (ha.whiskerRight _) (categoricalEquivalences.id_mem _)

end LeftExtensionCylinder

open LeftExtensionCylinder in
/-- This change of source preserves the pointwise Kan condition when the
source comparison is a categorical equivalence. -/
theorem IsLeftKanExtensionAlong.changeSource_of_categoricalEquivalence
    {A B C D : SSet.{u}} [D.Quasicategory] {a : A ⟶ B} {f : B ⟶ C}
    {F : LeftExtensionCylinder f ⟶ D} (hF : IsLeftKanExtensionAlong F)
    (ha : categoricalEquivalences a) : IsLeftKanExtensionAlong (changeSource a f ≫ F) := by
  obtain ⟨W⟩ := hF
  refine ⟨⟨W.shape, W.quasicategory, W.projection, changeSource a f ≫ W.fromCylinder,
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_changeSource a f ha)
      W.categoricalEquivalence, ?_, W.diagram, ?_, W.isLeftKan⟩⟩
  · rw [Category.assoc, W.overInterval, changeSource_projection]
  · rw [Category.assoc, W.fac]

private theorem cocartesianEdge_restrictFullSubcategory {Q S : SSet.{u}}
    {p : Q ⟶ S} (P : ObjectProperty Q.HomotopyCategory)
    {e : (Δ[1] : SSet.{u}) ⟶ (fullSubcategory Q P : SSet.{u})}
    (he : IsCocartesianEdge p (e ≫ (fullSubcategory Q P).ι)) :
    IsCocartesianEdge ((fullSubcategory Q P).ι ≫ p) e := by
  rw [isCocartesianEdge_iff_hasLift_firstOuterHorn] at he ⊢
  intro n d c sq hedge
  let i := (fullSubcategory Q P).ι
  let over : CommSq (d ≫ i) (horn (0 + n + 2) 0).ι p c := ⟨by
    rw [Category.assoc]
    exact sq.w⟩
  obtain ⟨l⟩ := (he n over (by rw [← Category.assoc, hedge])).exists_lift
  have hRange : Subcomplex.range l.l ≤ fullSubcategory Q P := by
    apply range_le_fullSubcategory_of_vertices
    intro x
    let v : (Λ[0 + n + 2, 0] : SSet.{u}) _⦋0⦌ := ⟨x, by rw [horn_obj_zero]; trivial⟩
    have h := ConcreteCategory.congr_hom (congr_app l.fac_left (op ⦋0⦌)) v
    change l.l.app (op ⦋0⦌) x = (d.app (op ⦋0⦌) v).val at h
    rw [h]
    exact (mem_fullSubcategory_obj_zero P _).1 (d.app (op ⦋0⦌) v).property
  refine CommSq.HasLift.mk' ⟨Subcomplex.lift l.l hRange, ?_, ?_⟩
  · apply (cancel_mono i).1
    rw [Category.assoc, Subcomplex.lift_ι]
    exact l.fac_left
  · change Subcomplex.lift l.l hRange ≫ i ≫ p = c
    rw [Subcomplex.lift_ι_assoc]
    exact l.fac_right

/-- Restrict a cocartesian interval fibration to a full subcategory that
contains every time-one vertex. The transition remains cocartesian. -/
theorem isCocartesianFibration_restrictIntervalFullSubcategory {Q : SSet.{u}}
    {p : Q ⟶ Δ[1]} (hp : IsCocartesianFibration p) (P : ObjectProperty Q.HomotopyCategory)
    (hP : ∀ x : Q _⦋0⦌, p.app (op ⦋0⦌) x = stdSimplex.obj₀Equiv.symm (1 : Fin 2) →
      P (HomotopyCategory.mk x)) : IsCocartesianFibration ((fullSubcategory Q P).ι ≫ p) := by
  let i := (fullSubcategory Q P).ι
  have hp' := (isCocartesianFibration_iff_shared _).1 hp
  have hi' := (innerFibration_iff _).1 (innerFibration_fullSubcategory_ι P)
  have hInner := innerFibrations.comp_mem _ _ hi' hp'.1
  let : InnerFibration (i ≫ p) := ⟨hInner⟩
  apply (isCocartesianFibration_iff_shared _).2
  refine ⟨hInner, fun x e hx ↦ ?_⟩
  rcases IntervalCorrespondence.intervalEdge_eq_id_or_const e with rfl | ⟨k, rfl⟩

  · obtain ⟨g, h₀, h₁, hcart⟩ := hp'.2 (x ≫ i) (𝟙 _) (by simpa only [Category.assoc] using hx)
    have hg : Subcomplex.range g ≤ fullSubcategory Q P := by
      apply range_le_fullSubcategory_of_vertices
      intro z
      let k := stdSimplex.obj₀Equiv z
      have hz : stdSimplex.obj₀Equiv.symm k = z := Equiv.symm_apply_apply _ _
      rcases (show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide) k with hk | hk
      · apply (mem_fullSubcategory_obj_zero P _).1
        have h := congrArg SSet.yonedaEquiv h₀
        simp only [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const] at h
        change g.app (op ⦋0⦌) _ = (SSet.yonedaEquiv x).val at h
        rw [← hz, hk, h]
        exact (SSet.yonedaEquiv x).property
      · apply hP
        rw [← types_comp_apply, ← NatTrans.comp_app, h₁, NatTrans.id_app, ConcreteCategory.id_apply, ← hz, hk]
    let g' := Subcomplex.lift g hg
    refine ⟨g', ?_, ?_, ?_⟩
    · apply (cancel_mono i).1
      change stdSimplex.δ (1 : Fin 2) ≫ g' ≫ i = x ≫ i
      rw [Subcomplex.lift_ι]
      exact h₀
    · change g' ≫ i ≫ p = _
      rw [Subcomplex.lift_ι_assoc]
      exact h₁
    · apply (isCocartesianEdge_iff_shared _ _).1
      apply cocartesianEdge_restrictFullSubcategory P
      rw [Subcomplex.lift_ι]
      exact (isCocartesianEdge_iff_shared _ _).2 hcart
  · let v := SSet.yonedaEquiv x
    have hv : SSet.const v = x := by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    refine ⟨SSet.const v, ?_, ?_, LeanFormalizations.Quasicategories.isCocartesianEdge_const _ _⟩
    · rwa [SSet.comp_const]
    · rw [SSet.const_comp]
      have hx' : x ≫ (i ≫ p) = SSet.const (stdSimplex.obj₀Equiv.symm k) := hx.trans (SSet.comp_const _ _)
      have h := congrArg SSet.yonedaEquiv hx'
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
      exact congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ (SSet.const z : (Δ[1] : SSet.{u}) ⟶ Δ[1])) h


/-- The actual endpoint fiber of a restricted interval diagram is the
preimage of the full subcategory in the original endpoint fiber. -/
def fullSubcategoryCorrespondenceFiberIso {Q : SSet.{u}} (p : Q ⟶ Δ[1])
    (P : ObjectProperty Q.HomotopyCategory) (k : Fin 2) :
    ((fullSubcategory Q P).preimage (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm k) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) : SSet.{u}) ≅
      correspondenceFiber ((fullSubcategory Q P).ι ≫ p) k :=
  (((fullSubcategory Q P).isPullback_fromPreimage (pullback.fst p
    (SSet.const (stdSimplex.obj₀Equiv.symm k) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))).paste_vert (IsPullback.of_hasPullback p _)).isoPullback

@[reassoc]
theorem fullSubcategoryCorrespondenceFiberIso_hom_fst {Q : SSet.{u}} (p : Q ⟶ Δ[1])
    (P : ObjectProperty Q.HomotopyCategory) (k : Fin 2) :
    (fullSubcategoryCorrespondenceFiberIso p P k).hom ≫ pullback.fst _ _ =
      (fullSubcategory Q P).fromPreimage (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm k) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) :=
  IsPullback.isoPullback_hom_fst _


open PointwiseKanExtension in
set_option backward.isDefEq.respectTransparency false in
/-- The actual comma cones satisfy the absolute form of HTT 4.3.2.8. -/
theorem isColimit_inducedCommaCone_of_middleExtension {B D : SSet.{u}}
    [B.Quasicategory] [D.Quasicategory] {P₀ P₁ : ObjectProperty B.HomotopyCategory}
    (h : P₀ ≤ P₁) (F : B ⟶ D)
    (h₁ : ∀ x : (fullSubcategory B P₁ : SSet.{u}) _⦋0⦌,
      IsColimitDiagram (inducedCommaCone
        (P₀.inverseImage (mapHomotopyCategory (fullSubcategory B P₁).ι))
        ((fullSubcategory B P₁).ι ≫ F) x))
    (hF : ∀ x : B _⦋0⦌, IsColimitDiagram (inducedCommaCone P₁ F x))
    (x : B _⦋0⦌) : IsColimitDiagram (inducedCommaCone P₀ F x) := by
  let p : D ⟶ (⊤_ SSet.{u}) := terminal.from D
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  let : InnerFibration p := by dsimp only [p]; infer_instance
  have absolute {K : SSet.{u}} (c : simplicialRightCone K ⟶ D) :
      PointwiseKanExtension.IsRelativeColimitDiagram p c ↔ IsColimitDiagram c := by
    rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared]
    exact isRelativeColimitDiagram_terminal_iff c
  have hP₁ : IsPointwiseRelativeLeftKanExtension
      (P₀.inverseImage (mapHomotopyCategory (fullSubcategory B P₁).ι))
      ((fullSubcategory _ _).ι ≫ ((fullSubcategory B P₁).ι ≫ F)) p
      (terminal.from (fullSubcategory B P₁ : SSet.{u})) ((fullSubcategory B P₁).ι ≫ F) :=
    ⟨rfl, terminalIsTerminal.hom_ext _ _, fun x ↦ (absolute _).2 (h₁ x)⟩
  have hP : IsPointwiseRelativeLeftKanExtension P₁ ((fullSubcategory B P₁).ι ≫ F) p
      (terminal.from B) F := ⟨rfl, terminalIsTerminal.hom_ext _ _, fun x ↦ (absolute _).2 (hF x)⟩
  exact (absolute _).1
    (((isPointwiseRelativeLeftKanExtension_iff_of_middleExtension h F p (terminal.from B)
      (by simpa only [terminal.comp_from] using hP₁)).1 hP).pointwise x)


namespace AdjunctionUnitTransformation

variable {A C D X : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}

/-- Restrict only the source of the actual unit extension. Its prism is the
original unit whiskered by `j` and then postcomposed by `T`. -/
def leftExtensionAlongSource (η : AdjunctionUnitTransformation f g) (j : A ⟶ C) (T : C ⟶ X) :
    LeftExtension (j ≫ f) (j ≫ T) :=
  LeftExtension.ofCylinder (LeftExtensionCylinder.changeSource j f ≫ (η.leftExtension T).toCylinder)
    (by rw [← Category.assoc, LeftExtensionCylinder.sourceIn_changeSource, Category.assoc, LeftExtension.sourceIn_toCylinder])

@[simp]
theorem leftExtensionAlongSource_target (η : AdjunctionUnitTransformation f g) (j : A ⟶ C)
    (T : C ⟶ X) : (η.leftExtensionAlongSource j T).target = g ≫ T := by
  rw [leftExtensionAlongSource, LeftExtension.ofCylinder_target,
    LeftExtensionCylinder.targetIn_changeSource_assoc, LeftExtension.targetIn_toCylinder,
    leftExtension_target]

@[reassoc (attr := simp)]
theorem prismIn_leftExtensionAlongSource_toCylinder (η : AdjunctionUnitTransformation f g)
    (j : A ⟶ C) (T : C ⟶ X) :
    LeftExtensionCylinder.prismIn (j ≫ f) ≫ (η.leftExtensionAlongSource j T).toCylinder =
      (j ▷ (Δ[1] : SSet.{u})) ≫ η.h ≫ T := by
  rw [LeftExtension.prismIn_toCylinder, leftExtensionAlongSource, LeftExtension.ofCylinder_edge,
    Equiv.symm_apply_apply, uncurry_curry, LeftExtensionCylinder.prismIn_changeSource_assoc,
    prismIn_leftExtension_toCylinder]

end AdjunctionUnitTransformation

open PresheafAmbient in
/-- The literal unit-induced extension used in Corollary 5.2.6.5, including
its original Yoneda restriction and the unchanged right-adjoint composite. -/
abbrev presheafYonedaUnitExtension (A : SSet.{u}) {D : SSet.{max (u+1) w}}
    {F : PresheafAmbient.presheaves.{u,w} A ⟶ D} {G : D ⟶ PresheafAmbient.presheaves.{u,w} A} (η : AdjunctionUnitTransformation F G) :
    LeftExtension (yoneda A ≫ F) (yoneda A ≫ F) :=
  η.leftExtensionAlongSource (yoneda A) F

/-- The actual first step of the right adjoint of Corollary 5.2.6.5, in
the value universe of the large target. The comparison into small-space
presheaves must preserve this original precomposition. -/
def largeRestrictedYoneda {C D : SSet.{u}} (f : C ⟶ D) :
    (SSet.uliftFunctor.{u+1,u}).obj D ⟶ presheaves C :=
  printedYonedaEmbedding D ≫ presheaves.restrict f

@[reassoc]
theorem largeRestrictedYoneda_uncurry {C D : SSet.{u}} (f : C ⟶ D) :
    uncurry (largeRestrictedYoneda f) =
      (presheaves.oppositeLift f ▷ (SSet.uliftFunctor.{u+1,u}).obj D) ≫ uncurry (printedYonedaEmbedding D) :=
  presheaves.restrict_uncurry f (printedYonedaEmbedding D)

/-- The corrected target in Lemma 5.2.6.7 is the presheaf category of `B`.
This is the actual square on the given original map `f`, with that target. -/
theorem printedYonedaSquare_for_restrictionKan {A B : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] (f : A ⟶ B) :
    AreHomotopic (printedYonedaEmbedding A ≫ presheaves.pushforward f)
      ((SSet.uliftFunctor.{u+1,u}).map f ≫ printedYonedaEmbedding B) :=
  (presheaves.printedPresheafFunctor_adjunction f).2.2

/-- The actual unit on the pushforward and precomposition gives the
extension over `P(B)` used in Lemma 5.2.6.7. -/
theorem isLeftKan_pushforwardUnit_extension {A B : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] {X : SSet.{u+1}} [X.Quasicategory]
    (f : A ⟶ B) (H : presheaves A ⟶ X) :
    ((presheaves.pushforwardUnit f).leftExtension H).IsLeftKan :=
  (presheaves.pushforwardUnit_isUnit f).isLeftKanExtension H


abbrev restrictedKanSource {A : SSet.{u}} {X : SSet.{u+1}} (H : presheaves A ⟶ X) :=
  printedYonedaEmbedding A ≫ H

abbrev restrictedKanMiddle {A B : SSet.{u}} {X : SSet.{u+1}} (f : A ⟶ B)
    (H : presheaves A ⟶ X) :=
  printedYonedaEmbedding A ≫ presheaves.pushforward f ≫ presheaves.restrict f ≫ H

abbrev restrictedKanTarget {A B : SSet.{u}} {X : SSet.{u+1}} (f : A ⟶ B)
    (H : presheaves A ⟶ X) := largeRestrictedYoneda f ≫ H

/-- The first short edge uses the specified adjunction unit on the literal
Yoneda source. -/
def printedRestrictionKanUnitEdge {A B : SSet.{u}} {X : SSet.{u+1}}
    (f : A ⟶ B) (H : presheaves A ⟶ X) :
    ((ihom ((SSet.uliftFunctor.{u+1,u}).obj A)).obj X).Edge
      (functionSpaceVertexEquiv _ _ (restrictedKanSource H))
      (functionSpaceVertexEquiv _ _ (restrictedKanMiddle f H)) := by
  let E := (presheaves.pushforwardUnit f).leftExtensionAlongSource (printedYonedaEmbedding A) H
  refine E.edge.ofEq rfl (congrArg (functionSpaceVertexEquiv _ _) ?_)
  have hE : E.target = presheaves.restrict f ≫ H :=
    (presheaves.pushforwardUnit f).leftExtensionAlongSource_target _ _
  rw [hE]
  exact Category.assoc _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The original chosen unit and the corrected target Yoneda square form
a triangle whose long edge has the prescribed target of HTT 5.2.6.7. -/
theorem exists_printedRestrictionKanTriangle {A B : SSet.{u}} {X : SSet.{u+1}}
    [A.Quasicategory] [B.Quasicategory] [X.Quasicategory] (f : A ⟶ B) (H : presheaves A ⟶ X) :
    ∃ (e : LeftExtension ((SSet.uliftFunctor.{u+1,u}).map f) (restrictedKanSource H))
      (_he : e.target = restrictedKanTarget f H),
      ∃ (b : ((ihom ((SSet.uliftFunctor.{u+1,u}).obj A)).obj X).Edge
        (functionSpaceVertexEquiv _ _ (restrictedKanMiddle f H))
        (functionSpaceVertexEquiv _ _ (((SSet.uliftFunctor.{u+1,u}).map f) ≫ e.target))),
          IsIso (SSet.HomotopyCategory.homMk b) ∧
            Nonempty (Edge.CompStruct (printedRestrictionKanUnitEdge f H) b e.edge) := by
  let C := (SSet.uliftFunctor.{u+1,u}).obj A
  let a := (SSet.uliftFunctor.{u+1,u}).map f
  have h : AreHomotopic (restrictedKanMiddle f H) (a ≫ restrictedKanTarget f H) := by
    simpa only [a, restrictedKanMiddle, restrictedKanTarget, largeRestrictedYoneda, Category.assoc] using
      (printedYonedaSquare_for_restrictionKan f).comp_right (presheaves.restrict f ≫ H)
  obtain ⟨b, h₀, h₁, hIso⟩ := (areHomotopic_iff_exists_equivalenceEdge _ _).1 h
  rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h₀ h₁
  let s : ((ihom C).obj X).Edge (functionSpaceVertexEquiv _ _ (restrictedKanMiddle f H))
      (functionSpaceVertexEquiv _ _ (a ≫ restrictedKanTarget f H)) := Edge.mk b h₀ h₁
  let : ((ihom C).obj X).Quasicategory := functorSimplicialSet_quasicategory C X
  let : (functorSimplicialSet (SSet.uliftFunctor.{u+1,u}.obj A) X).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let r := printedRestrictionKanUnitEdge f H
  refine ⟨⟨restrictedKanTarget f H, r.comp s⟩, rfl, s, ?_, ⟨r.compStruct s⟩⟩
  apply (isIso_homMk_iff_nonempty_invStruct _).2
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hIso
  exact ⟨I.ofEq rfl⟩


namespace PointwiseKanExtension

section RestrictedLink

variable {A B S : SSet.{u}} (P : ObjectProperty B.HomotopyCategory)
variable (i : A ⟶ (fullSubcategory B P : SSet.{u})) (σ : S ⟶ (fullSubcategory B P : SSet.{u}))

abbrev selectedIn := (fullSubcategory B P).ι
abbrev ambientLink := relativeLink (i ≫ selectedIn P) (σ ≫ selectedIn P)

private def selectedEvaluation : simplicialJoin (ambientLink P i σ) S ⟶ (fullSubcategory B P : SSet.{u}) :=
  Subcomplex.lift (linkEvaluation (i ≫ selectedIn P) (σ ≫ selectedIn P)) (by
    apply range_le_fullSubcategory_of_vertices
    intro x
    rcases simplicialJoin_vertex_mem_range (ambientLink P i σ) S x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · change P (HomotopyCategory.mk ((simplicialJoinInl _ _ ≫
        linkEvaluation (i ≫ selectedIn P) (σ ≫ selectedIn P)).app (op ⦋0⦌) y))
      rw [linkEvaluation_inl, ← Category.assoc]
      exact (mem_fullSubcategory_obj_zero P _).1 (((linkProjection _ _ ≫ i).app (op ⦋0⦌)) y).property
    · change P (HomotopyCategory.mk ((simplicialJoinInr _ _ ≫
        linkEvaluation (i ≫ selectedIn P) (σ ≫ selectedIn P)).app (op ⦋0⦌) y))
      rw [linkEvaluation_inr]
      exact (mem_fullSubcategory_obj_zero P _).1 (σ.app (op ⦋0⦌) y).property)

@[reassoc]
private theorem selectedEvaluation_inl :
    simplicialJoinInl _ _ ≫ selectedEvaluation P i σ =
      linkProjection (i ≫ selectedIn P) (σ ≫ selectedIn P) ≫ i := by
  apply (cancel_mono (selectedIn P)).1
  rw [Category.assoc, selectedEvaluation, Subcomplex.lift_ι, linkEvaluation_inl, Category.assoc]

private theorem selectedEvaluation_inr : simplicialJoinInr _ _ ≫ selectedEvaluation P i σ = σ := by
  apply (cancel_mono (selectedIn P)).1
  rw [Category.assoc, selectedEvaluation, Subcomplex.lift_ι, linkEvaluation_inr]

private def toSelectedOvercategory : ambientLink P i σ ⟶ simplicialOvercategory σ :=
  (simplicialOvercategoryHomEquiv σ _).symm ⟨selectedEvaluation P i σ, selectedEvaluation_inr P i σ⟩

private theorem toSelectedOvercategory_evaluation :
    (simplicialOvercategoryHomEquiv σ _ (toSelectedOvercategory P i σ)).val = selectedEvaluation P i σ := by
  rw [toSelectedOvercategory, Equiv.apply_symm_apply]

private theorem toSelectedOvercategory_projection :
    toSelectedOvercategory P i σ ≫ simplicialOvercategoryProjection σ =
      linkProjection (i ≫ selectedIn P) (σ ≫ selectedIn P) ≫ i := by
  rw [simplicialOvercategoryProjection_homEquiv, toSelectedOvercategory_evaluation, selectedEvaluation_inl]

private theorem toSelectedOvercategory_postcomp :
    toSelectedOvercategory P i σ ≫ simplicialOvercategoryPostcomp σ (selectedIn P) =
      pullback.fst _ _ := by
  apply (simplicialOvercategoryHomEquiv (σ ≫ selectedIn P) _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_postcomp, toSelectedOvercategory_evaluation,
    selectedEvaluation, Subcomplex.lift_ι]
  have h := linkEvaluation_on_probe (i ≫ selectedIn P) (σ ≫ selectedIn P)
    (𝟙 (ambientLink P i σ))
  rw [Category.id_comp, ← prod_id, simplicialJoinBifunctor.map_id, Category.id_comp] at h
  exact h

/-- A relative link with both diagrams taking values in a full subcategory uses
the original ambient cones without removing any simplex. -/
def linkIsoFullSubcategory :
    relativeLink i σ ≅ ambientLink P i σ where
  hom := linkPostcomp (g₀ := 𝟙 A) (Category.id_comp _).symm rfl
  inv := pullback.lift (toSelectedOvercategory P i σ)
    (linkProjection (i ≫ selectedIn P) (σ ≫ selectedIn P))
    (toSelectedOvercategory_projection P i σ)
  hom_inv_id := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply (simplicialOvercategoryHomEquiv σ _).injective
      apply Subtype.ext
      apply (cancel_mono (selectedIn P)).1
      rw [← simplicialOvercategoryHomEquiv_postcomp, Category.assoc, toSelectedOvercategory_postcomp,
        show linkPostcomp (g₀ := 𝟙 A) (Category.id_comp (i ≫ selectedIn P)).symm rfl ≫ pullback.fst _ _ =
          pullback.fst _ _ ≫ simplicialOvercategoryPostcomp σ (selectedIn P) from by
            unfold linkPostcomp
            exact pullback.lift_fst _ _ _,
        simplicialOvercategoryHomEquiv_postcomp]
    · rw [Category.assoc, pullback.lift_snd, linkPostcomp_projection, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · have h : linkPostcomp (g₀ := 𝟙 A) (Category.id_comp (i ≫ selectedIn P)).symm rfl ≫ pullback.fst _ _ =
          pullback.fst _ _ ≫ simplicialOvercategoryPostcomp σ (selectedIn P) := by
        unfold linkPostcomp
        exact pullback.lift_fst _ _ _
      rw [Category.assoc, h, ← Category.assoc, pullback.lift_fst,
        toSelectedOvercategory_postcomp]
      simp only [Category.id_comp]
    · simp only [Category.assoc, linkPostcomp_projection, Category.comp_id, pullback.lift_snd, Category.id_comp]

@[reassoc]
theorem linkIsoFullSubcategory_evaluation :
    simplicialJoinBifunctor.map ((linkIsoFullSubcategory P i σ).hom ×ₘ 𝟙 S) ≫
      linkEvaluation (i ≫ selectedIn P) (σ ≫ selectedIn P) =
      linkEvaluation i σ ≫ selectedIn P :=
  linkPostcomp_evaluation (Category.id_comp _).symm rfl

end RestrictedLink

end PointwiseKanExtension

namespace PresheafUnitKan

open CartesianIntervalCorrespondence

variable {C D : SSet.{u}} (g : D ⟶ C) (P : ObjectProperty C.HomotopyCategory)

abbrev originalCorrespondence := correspondence g

/-- A full subcategory of the Cartesian correspondence which retains the
original target and selects exactly the specified source vertices. -/
def selectedProperty : ObjectProperty (originalCorrespondence g).total.HomotopyCategory := fun x ↦
  (originalCorrespondence g).projection.app (op ⦋0⦌) (HomotopyCategory.objEquiv x) = stdSimplex.obj₀Equiv.symm (1 : Fin 2) ∨
    P ((mapHomotopyCategory (sourceCoordinate g)).obj x)

abbrev selected := fullSubcategory (originalCorrespondence g).total (selectedProperty g P)

private theorem projection_source (x : C _⦋0⦌) :
    (originalCorrespondence g).projection.app (op ⦋0⦌) ((originalCorrespondence g).sourceInclusion.app (op ⦋0⦌) x) =
      stdSimplex.obj₀Equiv.symm (0 : Fin 2) := by
  exact ConcreteCategory.congr_hom (congr_app (sourceInclusion_over (originalCorrespondence g)) (op ⦋0⦌)) x

private theorem projection_target (x : D _⦋0⦌) :
    (originalCorrespondence g).projection.app (op ⦋0⦌) ((originalCorrespondence g).targetInclusion.app (op ⦋0⦌) x) =
      stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
  exact ConcreteCategory.congr_hom (congr_app (targetInclusion_over (originalCorrespondence g)) (op ⦋0⦌)) x

private theorem preimage_source : (selected g P).preimage (originalCorrespondence g).sourceInclusion = fullSubcategory C P := by
  rw [PointwiseKanExtension.fullSubcategory_preimage_eq]
  congr 1
  funext x
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
  simp only [ObjectProperty.prop_inverseImage_iff, HomotopyCategory.objEquiv_symm_apply,
    mapHomotopyCategory_obj_mk, selectedProperty]
  have h := ConcreteCategory.congr_hom (congr_app (sourceInclusion_sourceCoordinate g) (op ⦋0⦌)) x
  have h' : (sourceCoordinate g).app (op ⦋0⦌) ((originalCorrespondence g).sourceInclusion.app (op ⦋0⦌) x) = x := h
  apply propext
  change (((originalCorrespondence g).projection.app (op ⦋0⦌)
    ((originalCorrespondence g).sourceInclusion.app (op ⦋0⦌) x) = stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ∨
    P (HomotopyCategory.mk ((sourceCoordinate g).app (op ⦋0⦌)
      ((originalCorrespondence g).sourceInclusion.app (op ⦋0⦌) x)))) ↔ P (HomotopyCategory.mk x)
  rw [h', projection_source]
  exact ⟨fun h ↦ h.elim (fun h01 ↦ (by decide : (0 : Fin 2) ≠ 1)
    (stdSimplex.obj₀Equiv.symm.injective h01) |>.elim) id, Or.inr⟩

private theorem preimage_target : (selected g P).preimage (originalCorrespondence g).targetInclusion = (⊤ : D.Subcomplex) := by
  apply top_unique
  intro d y _
  change (originalCorrespondence g).targetInclusion.app d y ∈ (selected g P).obj d
  rw [mem_fullSubcategory_obj]
  intro a
  left
  change (originalCorrespondence g).projection.app (op ⦋0⦌)
    ((originalCorrespondence g).total.map a.op ((originalCorrespondence g).targetInclusion.app d y)) = _
  rw [← NatTrans.naturality_apply, projection_target]

abbrev selectedTime := (selected g P).ι ≫ (originalCorrespondence g).projection

private def preimageIsoOfIso {A B : SSet.{u}} (f : A ⟶ B) [IsIso f] (S : B.Subcomplex) :
    (S.preimage f : SSet.{u}) ≅ (S : SSet.{u}) :=
  let : IsIso (S.fromPreimage f) := (S.isPullback_fromPreimage f).isIso_fst_of_isIso
  asIso (S.fromPreimage f)

/-- The selected interval has exactly the original full subcategory at time zero. -/
def selectedSourceIso : (fullSubcategory C P : SSet.{u}) ≅ correspondenceFiber (selectedTime g P) 0 := by
  let k : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))
  let S := (selected g P).preimage (pullback.fst (originalCorrespondence g).projection k)
  have he : S.preimage (originalCorrespondence g).source = fullSubcategory C P :=
    (Subcomplex.preimage_comp _ _ _).symm.trans (preimage_source g P)
  exact Subcomplex.eqToIso he.symm ≪≫ preimageIsoOfIso (originalCorrespondence g).source S ≪≫
    fullSubcategoryCorrespondenceFiberIso (originalCorrespondence g).projection (selectedProperty g P) 0

/-- The selected interval retains the whole original target at time one. -/
def selectedTargetIso : D ≅ correspondenceFiber (selectedTime g P) 1 := by
  let k : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))
  let S := (selected g P).preimage (pullback.fst (originalCorrespondence g).projection k)
  have he : S.preimage (originalCorrespondence g).target = ⊤ :=
    (Subcomplex.preimage_comp _ _ _).symm.trans (preimage_target g P)
  exact (Subcomplex.topIso D).symm ≪≫ Subcomplex.eqToIso he.symm ≪≫
    preimageIsoOfIso (originalCorrespondence g).target S ≪≫
    fullSubcategoryCorrespondenceFiberIso (originalCorrespondence g).projection (selectedProperty g P) 1

/-- The actual strict interval model after restriction of the source. -/
abbrev selectedCorrespondence : IntervalCorrespondence (fullSubcategory C P : SSet.{u}) D where
  total := selected g P
  projection := selectedTime g P
  source := (selectedSourceIso g P).hom
  target := (selectedTargetIso g P).hom
  sourceEquivalence := categoricalEquivalences.of_isIso _
  targetEquivalence := categoricalEquivalences.of_isIso _

@[reassoc]
theorem selectedCorrespondence_sourceInclusion :
    (selectedCorrespondence g P).sourceInclusion ≫ (selected g P).ι =
      (fullSubcategory C P).ι ≫ (originalCorrespondence g).sourceInclusion := by
  simp only [selectedCorrespondence, selectedSourceIso, IntervalCorrespondence.sourceInclusion,
    Iso.trans_hom, Category.assoc, fullSubcategoryCorrespondenceFiberIso_hom_fst_assoc,
    preimageIsoOfIso, asIso_hom]
  simp [Subcomplex.eqToIso]

@[reassoc]
theorem selectedCorrespondence_targetInclusion :
    (selectedCorrespondence g P).targetInclusion ≫ (selected g P).ι =
      (originalCorrespondence g).targetInclusion := by
  simp only [selectedCorrespondence, selectedTargetIso, IntervalCorrespondence.targetInclusion,
    Iso.trans_hom, Iso.symm_hom, Category.assoc, fullSubcategoryCorrespondenceFiberIso_hom_fst_assoc,
    preimageIsoOfIso, asIso_hom]
  simp [Subcomplex.eqToIso]

private theorem selected_timeOne (x : (originalCorrespondence g).total _⦋0⦌)
    (hx : (originalCorrespondence g).projection.app (op ⦋0⦌) x = stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :
    selectedProperty g P (HomotopyCategory.mk x) :=
  Or.inl hx

open IntervalCorrespondence in
private theorem precomposeIntervalFace {A B : SSet.{u}} (a : A ⟶ B) (k : Fin 2) :
    intervalFace A k ≫ (a ▷ (Δ[1] : SSet.{u})) = a ≫ intervalFace B k := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [intervalFace, SSet.comp_const]

open IntervalCorrespondence in
private theorem precomposeIntervalEdge {A B : SSet.{u}} (a : A ⟶ B) (x : A _⦋0⦌) :
    intervalEdge x ≫ (a ▷ (Δ[1] : SSet.{u})) = intervalEdge (a.app (op ⦋0⦌) x) := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [intervalEdge, SSet.const_comp]

open IntervalCorrespondence in
set_option backward.isDefEq.respectTransparency false in
private theorem range_restrictCylinder {f : C ⟶ D}
    (L : (originalCorrespondence g).Cylinder (originalCorrespondence g).sourceInclusion
      (f ≫ (originalCorrespondence g).targetInclusion)) :
    Subcomplex.range (((fullSubcategory C P).ι ▷ (Δ[1] : SSet.{u})) ≫ L.hom) ≤ selected g P := by
  let i := (fullSubcategory C P).ι
  let A := (fullSubcategory C P : SSet.{u})
  let W := ((i ▷ (Δ[1] : SSet.{u})) ≫ L.hom)
  apply range_le_fullSubcategory_of_vertices
  intro x
  let a := (fst A (Δ[1] : SSet.{u})).app (op ⦋0⦌) x
  let t := (snd A (Δ[1] : SSet.{u})).app (op ⦋0⦌) x
  let k := stdSimplex.obj₀Equiv t
  have ht : stdSimplex.obj₀Equiv.symm k = t := Equiv.symm_apply_apply _ _
  have hW : W ≫ (originalCorrespondence g).projection = snd A Δ[1] := by
    rw [Category.assoc, L.over, CartesianMonoidalCategory.whiskerRight_snd]
  rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) k with hk | hk
  · have hx : (intervalFace A 0).app (op ⦋0⦌) a = x := by
      apply Prod.ext
      · change (fst A Δ[1]).app (op ⦋0⦌) ((intervalFace A 0).app (op ⦋0⦌) a) = a
        exact ConcreteCategory.congr_hom (congr_app
          (CartesianMonoidalCategory.lift_fst (𝟙 A)
            (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))) (op ⦋0⦌)) a
      · change (snd A Δ[1]).app (op ⦋0⦌) ((intervalFace A 0).app (op ⦋0⦌) a) = t
        refine (ConcreteCategory.congr_hom (congr_app
          (CartesianMonoidalCategory.lift_snd (𝟙 A)
            (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))) (op ⦋0⦌)) a).trans ?_
        exact (congrArg stdSimplex.obj₀Equiv.symm hk.symm).trans ht
    have he : intervalFace A 0 ≫ W = i ≫ (originalCorrespondence g).sourceInclusion := by
      rw [← Category.assoc, precomposeIntervalFace, Category.assoc, L.atSource]
    rw [← hx]
    change selectedProperty g P (HomotopyCategory.mk ((intervalFace A 0 ≫ W).app (op ⦋0⦌) a))
    rw [he]
    right
    rw [mapHomotopyCategory_obj_mk]
    change P (HomotopyCategory.mk ((i ≫ (originalCorrespondence g).sourceInclusion ≫
      sourceCoordinate g).app (op ⦋0⦌) a))
    rw [sourceInclusion_sourceCoordinate, Category.comp_id]
    exact (mem_fullSubcategory_obj_zero P a.val).1 a.property
  · apply selected_timeOne
    have h := ConcreteCategory.congr_hom (congr_app hW (op ⦋0⦌)) x
    exact h.trans (ht.symm.trans (congrArg stdSimplex.obj₀Equiv.symm hk))

open IntervalCorrespondence in
set_option backward.isDefEq.respectTransparency false in
private abbrev restrictedCylinder {f : C ⟶ D}
    (L : (originalCorrespondence g).Cylinder (originalCorrespondence g).sourceInclusion
      (f ≫ (originalCorrespondence g).targetInclusion)) :
    (selectedCorrespondence g P).Cylinder (selectedCorrespondence g P).sourceInclusion
      (((fullSubcategory C P).ι ≫ f) ≫ (selectedCorrespondence g P).targetInclusion) where
  hom := Subcomplex.lift _ (range_restrictCylinder g P L)
  over := by
    change Subcomplex.lift _ (range_restrictCylinder g P L) ≫ (selected g P).ι ≫ (originalCorrespondence g).projection = _
    rw [Subcomplex.lift_ι_assoc, Category.assoc, L.over, CartesianMonoidalCategory.whiskerRight_snd]
  atSource := by
    apply (cancel_mono (selected g P).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, precomposeIntervalFace,
      Category.assoc, L.atSource, selectedCorrespondence_sourceInclusion]
  atTarget := by
    apply (cancel_mono (selected g P).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, precomposeIntervalFace,
      Category.assoc, L.atTarget, Category.assoc, selectedCorrespondence_targetInclusion, Category.assoc]

open IntervalCorrespondence in
private theorem isCocartesian_restrictedCylinder {f : C ⟶ D}
    (L : (originalCorrespondence g).Cylinder (originalCorrespondence g).sourceInclusion
      (f ≫ (originalCorrespondence g).targetInclusion))
    (hco : ∀ x : C _⦋0⦌, IsCocartesianEdge (originalCorrespondence g).projection (intervalEdge x ≫ L.hom))
    (x : (fullSubcategory C P : SSet.{u}) _⦋0⦌) :
    IsCocartesianEdge (selectedCorrespondence g P).projection
      (intervalEdge x ≫ (restrictedCylinder g P L).hom) := by
  apply cocartesianEdge_restrictFullSubcategory
  rw [Category.assoc, show (restrictedCylinder g P L).hom ≫ (selected g P).ι =
    ((fullSubcategory C P).ι ▷ (Δ[1] : SSet.{u})) ≫ L.hom from
      Subcomplex.lift_ι _ (range_restrictCylinder g P L),
    ← Category.assoc, precomposeIntervalEdge]
  exact hco x.val

open LeftKanExtension PointwiseKanExtension in
/-- The smaller source in the original interval correspondence, with its
membership recorded at the original vertex. -/
def selectedZeroProperty : ObjectProperty (originalCorrespondence g).total.HomotopyCategory := fun x ↦
  zeroVertices (originalCorrespondence g).projection x ∧ selectedProperty g P x

open LeftKanExtension in
private theorem selectedZeroProperty_le_zero :
    selectedZeroProperty g P ≤ zeroVertices (originalCorrespondence g).projection :=
  fun _ h ↦ h.1

private theorem selectedZeroProperty_le_selected :
    selectedZeroProperty g P ≤ selectedProperty g P :=
  fun _ h ↦ h.2

open LeftKanExtension in
private abbrev originalFullZero := fullSubcategory (originalCorrespondence g).total
  (zeroVertices (originalCorrespondence g).projection)

open LeftKanExtension in
private def originalSourceFullZeroIso : C ≅ (originalFullZero g : SSet.{u}) :=
  asIso (originalCorrespondence g).source ≪≫ zeroFiberIsoFullSubcategory (originalCorrespondence g).projection

@[reassoc]
private theorem originalSourceFullZeroIso_ι :
    (originalSourceFullZeroIso g).hom ≫ (originalFullZero g).ι =
      (originalCorrespondence g).sourceInclusion := by
  simp [originalSourceFullZeroIso, IntervalCorrespondence.sourceInclusion]

open LeftKanExtension in
private abbrev middleProperty : ObjectProperty (originalFullZero g : SSet.{u}).HomotopyCategory :=
  (selectedZeroProperty g P).inverseImage (mapHomotopyCategory (originalFullZero g).ι)

private theorem middleProperty_preimage :
    (fullSubcategory _ (middleProperty g P)).preimage (originalSourceFullZeroIso g).hom =
      fullSubcategory C P := by
  rw [PointwiseKanExtension.fullSubcategory_preimage_eq]
  congr 1
  funext x
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
  simp only [ObjectProperty.prop_inverseImage_iff, HomotopyCategory.objEquiv_symm_apply, middleProperty,
    mapHomotopyCategory_obj_mk]
  change selectedZeroProperty g P (HomotopyCategory.mk
    (((originalSourceFullZeroIso g).hom ≫ (originalFullZero g).ι).app (op ⦋0⦌) x)) = _
  rw [originalSourceFullZeroIso_ι]
  have h := ConcreteCategory.congr_hom (congr_app (sourceInclusion_sourceCoordinate g) (op ⦋0⦌)) x
  have h' : (sourceCoordinate g).app (op ⦋0⦌) ((originalCorrespondence g).sourceInclusion.app (op ⦋0⦌) x) = x := h
  change (_ ∧ (_ ∨ P (HomotopyCategory.mk ((sourceCoordinate g).app (op ⦋0⦌)
      ((originalCorrespondence g).sourceInclusion.app (op ⦋0⦌) x))))) = P (HomotopyCategory.mk x)
  apply propext
  rw [h']
  have hz : LeftKanExtension.zeroVertices (originalCorrespondence g).projection (HomotopyCategory.mk
      ((originalCorrespondence g).sourceInclusion.app (op ⦋0⦌) x)) := projection_source g x
  have hNe : ¬ ((originalCorrespondence g).projection.app (op ⦋0⦌)
      ((originalCorrespondence g).sourceInclusion.app (op ⦋0⦌) x) = stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
    rw [projection_source]
    exact fun he ↦ (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective he)
  exact ⟨fun h ↦ h.2.resolve_left hNe, fun h ↦ ⟨hz, Or.inr h⟩⟩

private def middleIso :
    (fullSubcategory C P : SSet.{u}) ≅ (fullSubcategory _ (middleProperty g P) : SSet.{u}) :=
  Subcomplex.eqToIso (middleProperty_preimage g P).symm ≪≫
    preimageIsoOfIso (originalSourceFullZeroIso g).hom (fullSubcategory _ (middleProperty g P))

@[reassoc]
private theorem middleIso_ι :
    (middleIso g P).hom ≫ (fullSubcategory _ (middleProperty g P)).ι =
      (fullSubcategory C P).ι ≫ (originalSourceFullZeroIso g).hom := by
  simp [middleIso, preimageIsoOfIso, Subcomplex.eqToIso]

open LeftKanExtension PointwiseKanExtension in
private def selectedZeroIso :
    zeroFiber (selectedTime g P) ≅
      (fullSubcategory (originalCorrespondence g).total (selectedZeroProperty g P) : SSet.{u}) := by
  have h : (zeroVertices (selectedTime g P)) =
      (selectedZeroProperty g P).inverseImage (mapHomotopyCategory (selected g P).ι) := by
    funext x
    obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
    exact propext ⟨fun hx ↦ ⟨hx, (mem_fullSubcategory_obj_zero (selectedProperty g P) x.val).1 x.property⟩,
      And.left⟩
  exact zeroFiberIsoFullSubcategory (selectedTime g P) ≪≫ Subcomplex.eqToIso (congrArg (fullSubcategory _) h) ≪≫
    nestedSubcategoryIso (selectedZeroProperty_le_selected g P)

open LeftKanExtension PointwiseKanExtension in
@[reassoc]
private theorem selectedZeroIso_ι :
    (selectedZeroIso g P).hom ≫ (fullSubcategory _ (selectedZeroProperty g P)).ι =
      zeroFiberInclusion (selectedTime g P) ≫ (selected g P).ι := by
  simp only [selectedZeroIso, Iso.trans_hom, Category.assoc, nestedSubcategoryIso]
  simp [pullPropertyMap_ι, Subcomplex.eqToIso]

open LeftKanExtension PointwiseKanExtension in
set_option backward.isDefEq.respectTransparency false in
private theorem isLeftKanFromZeroFiber_selected [C.Quasicategory] [D.Quasicategory]
    {X : SSet.{u}} [X.Quasicategory] (T : C ⟶ X)
    (hT : FullInclusionKanExtension.IsPointwiseLeftKan P T) :
    IsLeftKanFromZeroFiber (selectedTime g P) ((selected g P).ι ≫ sourceCoordinate g ≫ T) := by
  let M := originalCorrespondence g
  let U := sourceCoordinate g ≫ T
  let p := M.projection
  let P₁ := zeroVertices p
  let P₀ := selectedZeroProperty g P
  let i₁ := (originalFullZero g).ι
  let i₀ := (fullSubcategory M.total P₀).ι
  let i := (selected g P).ι
  let : InnerFibration p := (isCartesianFibration_correspondence g).innerFibration
  let : M.total.Quasicategory := quasicategory_of_innerFibration p
  let : (originalFullZero g : SSet.{u}).Quasicategory := quasicategory_fullSubcategory P₁
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  let : InnerFibration (terminal.from X) := by infer_instance
  have absolute {K : SSet.{u}} (c : simplicialRightCone K ⟶ X) :
      PointwiseKanExtension.IsRelativeColimitDiagram (terminal.from X) c ↔ IsColimitDiagram c := by
    rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared]
    exact isRelativeColimitDiagram_terminal_iff c
  have hR : ∀ x : M.total _⦋0⦌, IsColimitDiagram (inducedCommaCone P₁ U x) :=
    fun x ↦ (absolute _).1 (((isLeftKanFromZeroFiber_iff_pointwise p U).1
      (isLeftKanFromZeroFiber_sourceCoordinate g T)).pointwise x)
  have wF : T ≫ 𝟙 X = (originalSourceFullZeroIso g).hom ≫ i₁ ≫ U := by
    rw [Category.comp_id, originalSourceFullZeroIso_ι_assoc]
    change T = M.sourceInclusion ≫ sourceCoordinate g ≫ T
    rw [← Category.assoc, show M.sourceInclusion ≫ sourceCoordinate g = 𝟙 C from
      sourceInclusion_sourceCoordinate g, Category.id_comp]
  have wP : (fullSubcategory C P).ι ≫ (originalSourceFullZeroIso g).hom =
      (middleIso g P).hom ≫ (fullSubcategory _ (middleProperty g P)).ι :=
    (middleIso_ι g P).symm
  have hR₁ := (isPointwiseRelativeLeftKanExtension_iff_of_categoricalEquivalences
    (F := T) (F' := i₁ ≫ U) (p := terminal.from X) (p' := terminal.from X)
    wP wF (terminalIsTerminal.hom_ext _ _) (categoricalEquivalences.of_isIso (middleIso g P).hom)
    (categoricalEquivalences.of_isIso (originalSourceFullZeroIso g).hom)
    (categoricalEquivalences.id_mem X) (categoricalEquivalences.id_mem (⊤_ SSet.{u}))).1
    ⟨rfl, rfl, fun x ↦ (absolute _).2 (hT x)⟩
  have hR₀ : ∀ x : M.total _⦋0⦌, IsColimitDiagram (inducedCommaCone P₀ U x) :=
    isColimit_inducedCommaCone_of_middleExtension (selectedZeroProperty_le_zero g P) U
      (fun x ↦ (absolute _).1 (hR₁.pointwise x)) hR
  intro x
  let a := zeroFiberInclusion (selectedTime g P)
  let σ := SSet.yonedaEquiv.symm x
  let linkIso := linkIsoFullSubcategory (selectedProperty g P) a σ
  let : (selected g P : SSet.{u}).Quasicategory := quasicategory_fullSubcategory (selectedProperty g P)
  let : (zeroFiber (selectedTime g P)).Quasicategory := by
    let : (fullSubcategory (selected g P : SSet.{u}) (zeroVertices (selectedTime g P)) : SSet.{u}).Quasicategory :=
      quasicategory_fullSubcategory _
    let : InnerFibration (zeroFiberIsoFullSubcategory (selectedTime g P)).hom :=
      ⟨innerFibrations.of_isIso _⟩
    exact quasicategory_of_innerFibration (zeroFiberIsoFullSubcategory (selectedTime g P)).hom
  let : (fullSubcategory M.total P₀ : SSet.{u}).Quasicategory := quasicategory_fullSubcategory P₀
  have w : (a ≫ i) ≫ 𝟙 M.total = (selectedZeroIso g P).hom ≫ i₀ :=
    (Category.comp_id _).trans (selectedZeroIso_ι g P).symm
  let k : relativeLink (a ≫ i) (σ ≫ i) ⟶ relativeLink i₀ (σ ≫ i) :=
    linkPostcomp w (Category.comp_id (σ ≫ i))
  have hk : categoricalEquivalences k := categoricalEquivalences_linkPostcomp w
    (Category.comp_id (σ ≫ i)) (categoricalEquivalences.of_isIso _) (categoricalEquivalences.id_mem _)
  have hσ : SSet.yonedaEquiv.symm (i.app (op ⦋0⦌) x) = σ ≫ i := by
    apply SSet.yonedaEquiv.injective
    simp [σ]
  have h0 : IsColimitDiagram (linkEvaluation i₀ (σ ≫ i) ≫ U) := by
    rw [← hσ]
    exact hR₀ (i.app (op ⦋0⦌) x)
  have h1 := (isColimitDiagram_restrict_iff (isCofinal_of_isCategoricalEquivalence (.of_categoricalEquivalences k hk)) _).1 h0
  rw [show simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ linkEvaluation i₀ (σ ≫ i) ≫ U =
      linkEvaluation (a ≫ i) (σ ≫ i) ≫ U from by
    rw [← Category.assoc, linkPostcomp_evaluation w (Category.comp_id (σ ≫ i)), Category.comp_id]] at h1
  have h2 := (isColimitDiagram_restrict_iff (isCofinal_of_isIso linkIso.hom) _).1 h1
  rw [show simplicialJoinBifunctor.map (linkIso.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ linkEvaluation (a ≫ i) (σ ≫ i) ≫ U =
      linkEvaluation a σ ≫ i ≫ U from by
    rw [← Category.assoc, linkIsoFullSubcategory_evaluation, Category.assoc]] at h2
  exact h2

open LeftKanExtension IntervalCorrespondence PointwiseKanExtension in
set_option backward.isDefEq.respectTransparency false in
/-- Pasting a pointwise extension along a full inclusion with the extension
induced by the original adjunction unit yields the unit-induced extension
along the composite. Both endpoints and the prism are literal. -/
theorem isLeftKanExtensionAlong_fullSubcategory [C.Quasicategory] [D.Quasicategory]
    {X : SSet.{u}} [X.Quasicategory] {f : C ⟶ D}
    {η : AdjunctionUnitTransformation f g} (hη : η.IsUnit) (T : C ⟶ X)
    (hT : FullInclusionKanExtension.IsPointwiseLeftKan P T) :
    (η.leftExtensionAlongSource (fullSubcategory C P).ι T).IsLeftKan := by
  let M := originalCorrespondence g
  let R := selectedCorrespondence g P
  let i := (fullSubcategory C P).ι
  let j := (selected g P).ι
  obtain ⟨L, A, h₂, h₀, h₁, hL⟩ := exists_unitCylinder η
  have hco := (isUnit_iff_cylinderComponent_isCocartesian η L A h₂ h₀ h₁).1 hη
  let l := restrictedCylinder g P L
  let : InnerFibration M.projection := (isCartesianFibration_correspondence g).innerFibration
  let : M.total.Quasicategory := quasicategory_of_innerFibration M.projection
  have hpM : IsCocartesianFibration M.projection :=
    M.isCocartesianFibration_of_associatedLeft ⟨L, hco⟩
  have hpR : IsCocartesianFibration R.projection :=
    isCocartesianFibration_restrictIntervalFullSubcategory hpM (selectedProperty g P) (selected_timeOne g P)
  let : R.total.Quasicategory := quasicategory_fullSubcategory (selectedProperty g P)
  obtain ⟨c, hc, hover, hprism, htarget⟩ := R.exists_categoricalCylinderComparison hpR l
    (isCocartesian_restrictedCylinder g P L hco)
  refine ⟨⟨R.total, inferInstance, R.projection, c, hc, hover, j ≫ sourceCoordinate g ≫ T, ?_,
    isLeftKanFromZeroFiber_selected g P T hT⟩⟩
  apply (LeftExtensionCylinder.isPushout (i ≫ f)).hom_ext
  · rw [← Category.assoc, hprism]
    change l.hom ≫ j ≫ sourceCoordinate g ≫ T = _
    rw [show l.hom ≫ j ≫ sourceCoordinate g ≫ T =
      ((i ▷ (Δ[1] : SSet.{u})) ≫ L.hom) ≫ sourceCoordinate g ≫ T from
      Subcomplex.lift_ι_assoc _ (range_restrictCylinder g P L) _,
      Category.assoc, ← Category.assoc L.hom, hL,
      AdjunctionUnitTransformation.prismIn_leftExtensionAlongSource_toCylinder]
  · rw [← Category.assoc, htarget]
    rw [show R.targetInclusion ≫ j ≫ sourceCoordinate g ≫ T =
        (originalCorrespondence g).targetInclusion ≫ sourceCoordinate g ≫ T from
        (selectedCorrespondence_targetInclusion_assoc g P (sourceCoordinate g ≫ T)), ← Category.assoc,
      show (originalCorrespondence g).targetInclusion ≫ sourceCoordinate g = g from
        targetInclusion_sourceCoordinate g, LeftExtension.targetIn_toCylinder,
      AdjunctionUnitTransformation.leftExtensionAlongSource_target]


end PresheafUnitKan


open AdjunctionUnitTransformation in
set_option backward.isDefEq.respectTransparency false in
/-- Change a source by a categorical equivalence while retaining the exact
unit edge and target. -/
theorem isLeftKanExtensionAlongSource_comp {A B C D X : SSet.{u}}
    [X.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) (j : B ⟶ C) (a : A ⟶ B) (T : C ⟶ X)
    (h : (η.leftExtensionAlongSource j T).IsLeftKan) (ha : categoricalEquivalences a) :
    (η.leftExtensionAlongSource (a ≫ j) T).IsLeftKan := by
  have he : (η.leftExtensionAlongSource (a ≫ j) T).toCylinder =
      LeftExtensionCylinder.changeSource a (j ≫ f) ≫ (η.leftExtensionAlongSource j T).toCylinder := by
    apply (LeftExtensionCylinder.isPushout ((a ≫ j) ≫ f)).hom_ext
    · rw [prismIn_leftExtensionAlongSource_toCylinder]
      change _ = LeftExtensionCylinder.prismIn (a ≫ j ≫ f) ≫ _
      rw [LeftExtensionCylinder.prismIn_changeSource_assoc, prismIn_leftExtensionAlongSource_toCylinder]
      rw [comp_whiskerRight, Category.assoc]
    · rw [LeftExtension.targetIn_toCylinder, leftExtensionAlongSource_target]
      change _ = LeftExtensionCylinder.targetIn (a ≫ j ≫ f) ≫ _
      rw [LeftExtensionCylinder.targetIn_changeSource_assoc, LeftExtension.targetIn_toCylinder,
        leftExtensionAlongSource_target]
  change IsLeftKanExtensionAlong (η.leftExtensionAlongSource (a ≫ j) T).toCylinder
  rw [he]
  exact IsLeftKanExtensionAlong.changeSource_of_categoricalEquivalence h ha

open PresheafAmbient in
set_option backward.isDefEq.respectTransparency false in
/-- Whiskering the original adjunctive unit with a small-colimit-preserving
functor gives the left Kan extension along the original Yoneda restriction. -/
theorem isLeftKan_presheafYonedaWhiskeredUnit (A : SSet.{u})
    {D X : SSet.{max (u+1) w}} [D.Quasicategory] [X.Quasicategory]
    {F : PresheafAmbient.presheaves.{u,w} A ⟶ D} {G : D ⟶ PresheafAmbient.presheaves.{u,w} A}
    (H : PresheafAmbient.presheaves.{u,w} A ⟶ X) (hH : PreservesSmallColimits.{u} H)
    {η : AdjunctionUnitTransformation F G} (hη : η.IsUnit) :
    (η.leftExtensionAlongSource (yoneda A) H).IsLeftKan := by
  let P := representativeVertices.{u,w} A
  let i := (fullSubcategory _ P).ι
  let a := toFullVertexImage (yoneda.{u,w} A)
  have h₁ := PresheafUnitKan.isLeftKanExtensionAlong_fullSubcategory G P hη H
    (isPointwiseLeftKan_of_preservesSmallColimits A hH)
  have h₂ := isLeftKanExtensionAlongSource_comp η i a H h₁ (categoricalEquivalences_yonedaCorestriction A)
  change (η.leftExtensionAlongSource (yoneda A) H).IsLeftKan
  exact (toFullVertexImage_ι (yoneda.{u,w} A)) ▸ h₂

open PresheafAmbient in
/-- For a chosen adjunction of the original colimit-preserving functor, its
actual unit supplies the self left Kan extension of Corollary 5.2.6.5. -/
theorem isLeftKan_presheafYonedaUnitExtension (A : SSet.{u})
    {D : SSet.{max (u+1) w}} [D.Quasicategory]
    {F : PresheafAmbient.presheaves.{u,w} A ⟶ D} {G : D ⟶ PresheafAmbient.presheaves.{u,w} A}
    (hF : PreservesSmallColimits.{u} F) {η : AdjunctionUnitTransformation F G}
    (hη : η.IsUnit) : (presheafYonedaUnitExtension A η).IsLeftKan :=
  isLeftKan_presheafYonedaWhiskeredUnit A F hF hη


open PointwiseKanExtension in
/-- The actual relative link over a vertex is degreewise small when both its
original source and its ambient category are degreewise small. -/
theorem small_relativeLink_of_small {A B : SSet.{u}} (a : A ⟶ B) (y : B _⦋0⦌)
    (hA : FunctorToTypes.Small.{v} A) (hB : FunctorToTypes.Small.{v} B) :
    FunctorToTypes.Small.{v} (relativeLink a (SSet.yonedaEquiv.symm y)) := by
  intro d
  let b := SSet.yonedaEquiv.symm y
  let e := simplicialOvercategorySimplexEquiv b d.unop
  let j := simplicialJoinStdIso.{u} d.unop.len 0
  let := hB (op ⦋d.unop.len + 0 + 1⦌)
  let := hA d
  let : Small.{v} ((simplicialOvercategory b).obj d) := by
    change Small.{v} ((simplicialOvercategory b).obj (op d.unop))
    apply small_of_injective (f := fun z ↦ SSet.yonedaEquiv (j.inv ≫ (e z).val))
    intro z w h
    exact e.injective (Subtype.ext ((cancel_epi j.inv).1 (SSet.yonedaEquiv.injective h)))
  let p := simplicialOvercategoryProjection b
  let i : (relativeLink a b).obj d →
      (simplicialOvercategory b).obj d × A.obj d := fun x ↦
    ((pullback.fst p a).app d x, (pullback.snd p a).app d x)
  apply small_of_injective (f := i)
  intro x z h
  apply SSet.yonedaEquiv.symm.injective
  have hh : SSet.yonedaEquiv.symm x = SSet.yonedaEquiv.symm z := by
    apply pullback.hom_ext
    · apply SSet.yonedaEquiv.injective
      simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using congrArg Prod.fst h
    · apply SSet.yonedaEquiv.injective
      simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using congrArg Prod.snd h
  exact hh

open PointwiseKanExtension in
set_option backward.isDefEq.respectTransparency false in
/-- In a locally small target, the actual comma object of an original
small-source functor over a vertex has a small quasicategorical model. -/
theorem essentiallySmall_relativeLink_of_locallySmall {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (a : A ⟶ B) (y : B _⦋0⦌) (hA : FunctorToTypes.Small.{v} A)
    (hB : ∀ x z : B _⦋0⦌, IsEssentiallySmallSpace.{v} (HigherToposTheory.rightMappingSpace x z)) :
    IsEssentiallySmallQuasicategory.{v} (relativeLink a (SSet.yonedaEquiv.symm y)) := by
  let S : Set (B _⦋0⦌) := insert y (Set.range (a.app (op ⦋0⦌)))
  let P : ObjectProperty B.HomotopyCategory := fun x ↦ HomotopyCategory.objEquiv x ∈ S
  let J := (fullSubcategory B P : SSet.{u})
  let i : J ⟶ B := (fullSubcategory B P).ι
  let : Small.{v} (A _⦋0⦌) := hA _
  let hS : Small.{v} S := by dsimp [S]; infer_instance
  let : J.Quasicategory := quasicategory_fullSubcategory P
  obtain ⟨B₀, hB₀, hQ, e, he⟩ :=
    (locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall B).1 hB S hS
  let : B₀.Quasicategory := hQ
  obtain ⟨d, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have hd := (categoricalEquivalences_iff_exists_inverse d).2 ⟨e, h₂, h₁⟩
  let a' : A ⟶ J := Subcomplex.lift a (by
    apply range_le_fullSubcategory_of_vertices
    intro x
    exact Set.mem_insert_of_mem _ ⟨x, rfl⟩)
  let y' : J _⦋0⦌ := ⟨y, (mem_fullSubcategory_obj_zero P y).2 (Set.mem_insert _ _)⟩
  let b' : (Δ[0] : SSet.{u}) ⟶ J := SSet.yonedaEquiv.symm y'
  have hy : b' ≫ i = SSet.yonedaEquiv.symm y := by
    apply SSet.yonedaEquiv.injective
    simp [b', i, y']
  let y₀ := d.app (op ⦋0⦌) y'
  have h₀ : b' ≫ d = SSet.yonedaEquiv.symm y₀ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have w : a' ≫ d = 𝟙 A ≫ (a' ≫ d) := (Category.id_comp _).symm
  let c := linkPostcomp w h₀
  have hc : categoricalEquivalences c :=
    categoricalEquivalences_linkPostcomp w h₀ (categoricalEquivalences.id_mem A) hd
  let : (relativeLink a' b').Quasicategory := quasicategory_relativeLink a' b'
  let : (relativeLink (a' ≫ d) (SSet.yonedaEquiv.symm y₀)).Quasicategory := quasicategory_relativeLink _ _
  obtain ⟨r, hr₁, hr₂⟩ := (categoricalEquivalences_iff_exists_inverse c).1 hc
  have hr := (categoricalEquivalences_iff_exists_inverse r).2 ⟨c, hr₂, hr₁⟩
  let E := linkIsoFullSubcategory P a' b'
  have ht : a' ≫ i = a := Subcomplex.lift_ι _ _
  have hw : relativeLink (a' ≫ i) (b' ≫ i) = relativeLink a (SSet.yonedaEquiv.symm y) :=
    congrArg₂ (fun f g ↦ relativeLink f g) ht hy
  exact ⟨_, small_relativeLink_of_small (a' ≫ d) y₀ hA hB₀, inferInstance,
    r ≫ E.hom ≫ (eqToIso hw).hom,
    categoricalEquivalences.comp_mem _ _ hr (categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences.of_isIso _) (categoricalEquivalences.of_isIso _))⟩


/-- The lift of a prescribed colimit to an original overcategory projects
strictly to the selected original cone. -/
theorem exists_overcategoryCone_of_isColimitDiagram
    {K S D : SSet.{u}} (s : S ⟶ D) (b : K ⟶ simplicialOvercategory s)
    (q : simplicialRightCone K ⟶ D) (hw : simplicialJoinInl K Δ[0] ≫ q =
      b ≫ simplicialOvercategoryProjection s) (hq : IsColimitDiagram q) :
    ∃ q' : simplicialRightCone K ⟶ simplicialOvercategory s,
      simplicialJoinInl K Δ[0] ≫ q' = b ∧ q' ≫ simplicialOvercategoryProjection s = q := by
  let c₀ := (simplicialUndercategoryVertexEquiv (b ≫ simplicialOvercategoryProjection s)).symm ⟨q, hw⟩
  have hc₀ : IsInfinityColimit (b ≫ simplicialOvercategoryProjection s) c₀ :=
    (isInfinityColimit_iff_isColimitDiagram _ _).2 (by
      dsimp only [c₀]
      rw [Equiv.apply_symm_apply]
      exact hq)
  obtain ⟨c', hc'⟩ := exists_simplicialOvercategory_vertex_of_isInitial (overcategoryDiagramTranspose s b) hc₀
  let c := (simplicialUndercategoryOvercategoryIso s b).inv.app (op ⦋0⦌) c'
  have hΦ : (simplicialUndercategoryPostcomp b (simplicialOvercategoryProjection s)).app (op ⦋0⦌) c = c₀ := by
    rw [← simplicialUndercategoryOvercategoryIso_hom_projection s b]
    change (simplicialOvercategoryProjection _).app (op ⦋0⦌)
      (((simplicialUndercategoryOvercategoryIso s b).inv ≫
        (simplicialUndercategoryOvercategoryIso s b).hom).app (op ⦋0⦌) c') = c₀
    rw [Iso.inv_hom_id]
    exact hc'
  refine ⟨_, (simplicialUndercategoryVertexEquiv b c).property, ?_⟩
  change (simplicialUndercategoryVertexEquiv b c).val ≫ simplicialOvercategoryProjection s = _
  rw [← simplicialUndercategoryVertexEquiv_postcomp, hΦ]
  dsimp only [c₀]
  rw [Equiv.apply_symm_apply]


open PointwiseKanExtension in
set_option backward.isDefEq.respectTransparency false in
/-- If both images of a cone in the actual comma are the prescribed absolute
colimits, the same cone is colimiting in the comma. -/
theorem isColimit_relativeLink_of_comp_projections
    {K A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (a : A ⟶ B) (d : B _⦋0⦌) (q : simplicialRightCone K ⟶ relativeLink a (SSet.yonedaEquiv.symm d))
    (hq : IsColimitDiagram (q ≫ linkProjection a (SSet.yonedaEquiv.symm d)))
    (haq : IsColimitDiagram (q ≫ linkProjection a (SSet.yonedaEquiv.symm d) ≫ a)) :
    IsColimitDiagram q := by
  let s := SSet.yonedaEquiv.symm d
  let p := simplicialOvercategoryProjection s
  let j := pullback.fst p a
  let i := pullback.snd p a
  have hp_r := (isRightFibration_iff_rightFibrations p).1 (isRightFibration_simplicialOvercategoryProjection s)
  let : InnerFibration p := ⟨rightFibrations_le_innerFibrations _ hp_r⟩
  let : InnerFibration i := ⟨innerFibrations.of_isPullback (IsPullback.of_hasPullback p a)
    (rightFibrations_le_innerFibrations _ hp_r)⟩
  let : (simplicialOvercategory s).Quasicategory := quasicategory_of_innerFibration p
  let : (relativeLink a s).Quasicategory := quasicategory_of_innerFibration i
  have hq₀ : HigherToposTheory.IsRelativeColimitDiagram (terminal.from A) (q ≫ i) :=
    (isRelativeColimitDiagram_terminal_iff _).2 hq
  have hq₁ : HigherToposTheory.IsRelativeColimitDiagram (terminal.from B) ((q ≫ j) ≫ p) := by
    rw [isRelativeColimitDiagram_terminal_iff, Category.assoc, pullback.condition]
    exact haq
  have hc' := isColimitDiagram_of_isColimitDiagram_comp_projection s _ ((isRelativeColimitDiagram_terminal_iff _).1 hq₁)
  have hq₂ : HigherToposTheory.IsRelativeColimitDiagram (p ≫ terminal.from B) (q ≫ j) := by
    rw [terminal.comp_from, isRelativeColimitDiagram_terminal_iff]
    exact hc'
  have hq₃ := (isRelativeColimitDiagram_iff_comp p (terminal.from B) hq₁).2 hq₂
  have hq₄ : HigherToposTheory.IsRelativeColimitDiagram i q :=
    isRelativeColimitDiagram_of_isPullback (IsPullback.of_hasPullback p a) q hq₃
  have hq₅ := (isRelativeColimitDiagram_iff_comp i (terminal.from A) hq₀).1 hq₄
  rw [terminal.comp_from] at hq₅
  exact (isRelativeColimitDiagram_terminal_iff q).1 hq₅

open PointwiseKanExtension in
set_option backward.isDefEq.respectTransparency false in
/-- The actual pullback comma over an original functor has a colimit over
any selected original colimit which the functor preserves. -/
theorem exists_relativeLinkColimit_of_preserves_colimit
    {K A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (a : A ⟶ B) (d : B _⦋0⦌)
    (b : K ⟶ relativeLink a (SSet.yonedaEquiv.symm d)) (q : simplicialRightCone K ⟶ A)
    (hw : simplicialJoinInl K Δ[0] ≫ q = b ≫ linkProjection a (SSet.yonedaEquiv.symm d))
    (hq : IsColimitDiagram q) (haq : IsColimitDiagram (q ≫ a)) :
    ∃ q' : simplicialRightCone K ⟶ relativeLink a (SSet.yonedaEquiv.symm d),
      simplicialJoinInl K Δ[0] ≫ q' = b ∧ q' ≫ linkProjection a (SSet.yonedaEquiv.symm d) = q ∧
        IsColimitDiagram q' := by
  let s := SSet.yonedaEquiv.symm d
  let p := simplicialOvercategoryProjection s
  let j := pullback.fst p a
  let i := pullback.snd p a
  have hB : simplicialJoinInl K Δ[0] ≫ q ≫ a = (b ≫ j) ≫ p := by
    rw [← Category.assoc, hw]
    change (b ≫ i) ≫ a = (b ≫ j) ≫ p
    simp only [Category.assoc]
    exact congrArg (b ≫ ·) (pullback.condition (f := p) (g := a)).symm
  obtain ⟨c, hc, hc_p⟩ := exists_overcategoryCone_of_isColimitDiagram s (b ≫ j) (q ≫ a) hB haq
  let q' := pullback.lift c q hc_p
  have hcone : simplicialJoinInl K Δ[0] ≫ q' = b := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hc]
    · rw [Category.assoc, pullback.lift_snd, hw]
  refine ⟨q', hcone, pullback.lift_snd _ _ _, ?_⟩
  refine isColimit_relativeLink_of_comp_projections a d q' ?_ ?_
  · change IsColimitDiagram (q' ≫ i)
    rw [pullback.lift_snd]
    exact hq
  · change IsColimitDiagram (q' ≫ i ≫ a)
    rw [← Category.assoc, pullback.lift_snd]
    exact haq

open PointwiseKanExtension in
set_option backward.isDefEq.respectTransparency false in
/-- A dense full inclusion lifts along the actual original comma projection
when the functor creating the comma preserves the specified density cones. -/
theorem pointwiseLeftKan_comma_of_density
    {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (F : A ⟶ B) (d : B _⦋0⦌) (P : ObjectProperty A.HomotopyCategory)
    (hA : FullInclusionKanExtension.IsPointwiseLeftKan P (𝟙 A))
    (hF : FullInclusionKanExtension.IsPointwiseLeftKan P F) :
    FullInclusionKanExtension.IsPointwiseLeftKan
      (P.inverseImage (mapHomotopyCategory (linkProjection F (SSet.yonedaEquiv.symm d))))
      (𝟙 (relativeLink F (SSet.yonedaEquiv.symm d))) := by
  let s := SSet.yonedaEquiv.symm d
  let π := linkProjection F s
  let P' := P.inverseImage (mapHomotopyCategory π)
  have hπ : IsRightFibration π := (isRightFibration_iff_rightFibrations π).2
    (rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection s)))
  intro x
  let K := commaLink P' x
  let q : simplicialRightCone K ⟶ relativeLink F s := linkEvaluation (fullSubcategory _ P').ι (SSet.yonedaEquiv.symm x)
  have mkComparison {D : SSet.{u}} [D.Quasicategory] (T : A ⟶ D)
      (hT : FullInclusionKanExtension.IsPointwiseLeftKan P T) : IsColimitDiagram (q ≫ π ≫ T) := by
    let m := commaProjection π P x
    have hm : IsCofinal m := isCofinal_of_trivialKanFibrations (trivialKanFibrations_commaProjection π hπ P x)
    have h := (isColimitDiagram_restrict_iff hm _).1 (hT (π.app (op ⦋0⦌) x))
    rw [commaProjection_inducedCone] at h
    exact h
  change IsColimitDiagram (q ≫ 𝟙 _)
  rw [Category.comp_id]
  refine isColimit_relativeLink_of_comp_projections F d q ?_ (mkComparison F hF)
  simpa only [Category.comp_id] using mkComparison (𝟙 A) hA



open PresheafAmbient in
set_option backward.isDefEq.respectTransparency false in
/-- The pointwise presheaf colimits lift to an arbitrary common universe at
the original smallness bound, with the original prefix equation. -/
theorem ambientPresheaves_admitsSmallColimits (A : SSet.{u}) :
    AdmitsSmallColimits.{u} (PresheafAmbient.presheaves.{u,w} A) := by
  intro K hK d
  let : FunctorToTypes.Small.{u + 1} K := fun n ↦ by
    let : Small.{u} (K.obj n) := hK n
    exact Small.mk' ((equivShrink (K.obj n)).trans Equiv.ulift.{u + 1}.symm)
  let J := FunctorToTypes.shrink.{u + 1} K
  let e := IndAmbient.shrinkLiftIso.{u + 1, w} K
  let : FunctorToTypes.Small.{u} J := fun n ↦
    small_of_injective ((e.app n).toEquiv.injective.comp ULift.up_injective)
  let FF := fullyFaithfulSSetULift.{u + 1,w}
  let a : J ⟶ printedPresheaves A := FF.preimage (e.hom ≫ d)
  have ha : ambientLift.{u,w}.map a = e.hom ≫ d := FF.map_preimage _
  obtain ⟨q, hq, hcol⟩ := exists_colimitDiagram_functorSpaces a
  let Q : simplicialRightCone (ambientLift.{u,w}.obj J) ⟶ PresheafAmbient.presheaves.{u,w} A :=
    IndAmbient.liftCone.{u+1,w} q
  have hQ : simplicialRightConeDiagram.app (ambientLift.{u,w}.obj J) ≫ Q = e.hom ≫ d := by
    rw [IndAmbient.liftCone_diagram, hq, ha]
  refine ⟨simplicialRightConeFunctor.map e.inv ≫ Q, ?_, ?_⟩
  · rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc, hQ, Functor.id_map,
      Iso.inv_hom_id_assoc]
  · exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.inv) Q).1
      ((IndAmbient.isColimitDiagram_liftCone_iff.{u+1,w} q).2 hcol)

open PointwiseKanExtension PresheafAmbient in
/-- The original comma of a small-colimit-preserving functor on an ambient
presheaf category admits colimits at the original smallness bound. -/
theorem admitsSmallColimits_presheafComma
    (A : SSet.{u}) {D : SSet.{max (u+1) w}} [D.Quasicategory]
    (F : PresheafAmbient.presheaves.{u,w} A ⟶ D) (d : D _⦋0⦌)
    (hF : PreservesSmallColimits.{u} F) :
    AdmitsSmallColimits.{u} (relativeLink F (SSet.yonedaEquiv.symm d)) := by
  intro K hK b
  obtain ⟨q, hq, hcol⟩ := (ambientPresheaves_admitsSmallColimits A) (b ≫ linkProjection F (SSet.yonedaEquiv.symm d))
  obtain ⟨q', hq', _, hcol'⟩ := exists_relativeLinkColimit_of_preserves_colimit F d b q hq hcol (hF q hcol)
  exact ⟨q', hq', hcol'⟩


open PointwiseKanExtension in
set_option backward.isDefEq.respectTransparency false in
/-- A cone on a full dense subcategory extends to a cone over the original
identity. The entire restriction to the given cone remains strict. -/
theorem exists_identityCone_of_dense
    {E : SSet.{u}} [E.Quasicategory] (P : ObjectProperty E.HomotopyCategory)
    (hP : FullInclusionKanExtension.IsPointwiseLeftKan P (𝟙 E))
    (b : simplicialRightCone (fullSubcategory E P : SSet.{u}) ⟶ E)
    (hb : simplicialJoinInl (fullSubcategory E P : SSet.{u}) Δ[0] ≫ b = (fullSubcategory E P).ι) :
    ∃ q : simplicialRightCone E ⟶ E, simplicialJoinInl E Δ[0] ≫ q = 𝟙 E ∧
      simplicialRightConeFunctor.map (fullSubcategory E P).ι ≫ q = b := by
  let J := (fullSubcategory E P : SSet.{u})
  let i : J ⟶ E := (fullSubcategory E P).ι
  let s := simplicialJoinInr J (Δ[0] : SSet.{u}) ≫ b
  let p := simplicialOvercategoryProjection s
  let b₀ : J ⟶ simplicialOvercategory s :=
    (simplicialOvercategoryHomEquiv s J).symm ⟨b, rfl⟩
  have eval_b₀ : (simplicialOvercategoryHomEquiv s J b₀).val = b :=
    congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryHomEquiv s J) ⟨b, rfl⟩)
  have hb₀ : b₀ ≫ p = i ≫ 𝟙 E := by
    rw [Category.comp_id, simplicialOvercategoryProjection_homEquiv, eval_b₀]
    exact hb
  have hr := isRightFibration_simplicialOvercategoryProjection s
  let : InnerFibration p := ⟨rightFibrations_le_innerFibrations _ ((isRightFibration_iff_rightFibrations _).1 hr)⟩
  let : (simplicialOvercategory s).Quasicategory := quasicategory_of_innerFibration p
  have hCat := categoricalFibrations_of_quasicategoryIsofibrations (quasicategoryIsofibrations_of_isRightFibration hr)
  have hExists : HasRelativeCommaColimits P b₀ p (𝟙 E) := by
    intro x
    let a := linkProjection i (SSet.yonedaEquiv.symm x)
    let c := inducedCommaCone P (𝟙 E) x
    have h : simplicialJoinInl _ _ ≫ c = (a ≫ b₀) ≫ p := by
      rw [Category.assoc, hb₀]
      change simplicialJoinInl _ _ ≫ linkEvaluation i (SSet.yonedaEquiv.symm x) ≫ 𝟙 E = _
      rw [← Category.assoc, linkEvaluation_inl, Category.assoc]
    have hcol := hP x
    obtain ⟨f, hf, hfp⟩ := exists_overcategoryCone_of_isColimitDiagram s (a ≫ b₀) c h hcol
    have hfcol : IsColimitDiagram f := isColimitDiagram_of_isColimitDiagram_comp_projection s f (hfp.symm ▸ hcol)
    have hpcol : HigherToposTheory.IsRelativeColimitDiagram (terminal.from E) (f ≫ p) :=
      (isRelativeColimitDiagram_terminal_iff _).2 (hfp.symm ▸ hcol)
    have hrel : HigherToposTheory.IsRelativeColimitDiagram (p ≫ terminal.from E) f := by
      rw [terminal.comp_from, isRelativeColimitDiagram_terminal_iff]
      exact hfcol
    have hrel' := (isRelativeColimitDiagram_iff_comp p (terminal.from E) hpcol).2 hrel
    refine ⟨f, hf, hfp, ?_⟩
    rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared]
    exact hrel'
  obtain ⟨u, hU⟩ := (exists_pointwiseRelativeLeftKanExtension_iff P b₀ p (𝟙 E) hCat hb₀).2 hExists
  let q := (simplicialOvercategoryHomEquiv s E u).val
  refine ⟨q, ?_, ?_⟩
  · rw [← simplicialOvercategoryProjection_homEquiv]
    exact hU.base_eq
  · have h := simplicialOvercategoryHomEquiv_naturality s i u
    change (simplicialOvercategoryHomEquiv s J (i ≫ u)).val =
      simplicialRightConeFunctor.map i ≫ q at h
    rw [hU.prefix_eq, eval_b₀] at h
    exact h.symm


open PointwiseKanExtension in
set_option backward.isDefEq.respectTransparency false in
/-- The full subcategory of the actual adjunction comma lying over
representatives of a small dense source has a small model. -/
theorem essentiallySmall_representativesOfComma
    {S A B : SSet.{u}} [S.Quasicategory] [A.Quasicategory] [B.Quasicategory]
    (y : S ⟶ A) (hS : FunctorToTypes.Small.{v} S)
    (hy : categoricalEquivalences (toFullVertexImage y)) (F : A ⟶ B) (d : B _⦋0⦌)
    (hB : ∀ x z : B _⦋0⦌, IsEssentiallySmallSpace.{v} (HigherToposTheory.rightMappingSpace x z)) :
    IsEssentiallySmallQuasicategory.{v}
      (fullSubcategory (relativeLink F (SSet.yonedaEquiv.symm d))
        ((show ObjectProperty A.HomotopyCategory from
          fun x ↦ HomotopyCategory.objEquiv x ∈ Set.range (y.app (op ⦋0⦌))).inverseImage
          (mapHomotopyCategory (linkProjection F (SSet.yonedaEquiv.symm d))))).toSSet := by
  let s := SSet.yonedaEquiv.symm d
  let p := simplicialOvercategoryProjection s
  let π := linkProjection F s
  let P : ObjectProperty A.HomotopyCategory := fun x ↦ HomotopyCategory.objEquiv x ∈ Set.range (y.app (op ⦋0⦌))
  let P' := P.inverseImage (mapHomotopyCategory π)
  let i := (fullSubcategory A P).ι
  let J := (fullSubcategory (relativeLink F s) P' : SSet.{u})
  let y₀ : S ⟶ (fullSubcategory A P : SSet.{u}) := toFullVertexImage y
  have hπ : IsRightFibration (linkProjection (i ≫ F) s) :=
    (isRightFibration_iff_rightFibrations _).2 (rightFibrations.of_isPullback
      (IsPullback.of_hasPullback _ _) ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_simplicialOvercategoryProjection s)))
  let hCart := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 hπ).1
  have hyF : y₀ ≫ i ≫ F = y ≫ F := by rw [← Category.assoc, toFullVertexImage_ι]
  let e₀ : pullback (linkProjection (i ≫ F) s) y₀ ≅ relativeLink (y ≫ F) s :=
    pullbackLeftPullbackSndIso p (i ≫ F) y₀ ≪≫ eqToIso (congrArg (fun g : S ⟶ B ↦ pullback p g) hyF)
  let e₁ : J ≅ relativeLink (i ≫ F) s :=
    (isPullback_pullProperty π P).isoPullback ≪≫ pullbackLeftPullbackSndIso p F i
  obtain ⟨K, hK, hQ, c, hc⟩ := essentiallySmall_relativeLink_of_locallySmall (y ≫ F) d hS hB
  let : (fullSubcategory A P : SSet.{u}).Quasicategory := quasicategory_fullSubcategory P
  let : (relativeLink (i ≫ F) s).Quasicategory := quasicategory_relativeLink _ _
  have hk := (isCategoricalEquivalence_pullback_fst_of_isCartesianFibration hCart
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences y₀ hy)).categoricalEquivalences
  refine ⟨K, hK, hQ, c ≫ e₀.inv ≫ pullback.fst _ _ ≫ e₁.inv, ?_⟩
  exact categoricalEquivalences.comp_mem _ _ hc (categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso _) (categoricalEquivalences.comp_mem _ _ hk
      (categoricalEquivalences.of_isIso _)))

open PresheafAmbient in
set_option backward.isDefEq.respectTransparency false in
/-- A quasicategory with colimits at a fixed size and a full dense subcategory
of that essential size has a final object. -/
theorem exists_final_of_essentiallySmall_dense {E : SSet.{u}} [E.Quasicategory]
    (P : ObjectProperty E.HomotopyCategory)
    (hE : AdmitsSmallColimits.{v} E)
    (hP : FullInclusionKanExtension.IsPointwiseLeftKan P (𝟙 E))
    (hJ : IsEssentiallySmallQuasicategory.{v} (fullSubcategory E P : SSet.{u})) :
    ∃ t : E _⦋0⦌, IsFinal E t := by
  let J := (fullSubcategory E P : SSet.{u})
  let i := (fullSubcategory E P).ι
  obtain ⟨K, hK, _, g, hg⟩ := hJ
  let : FunctorToTypes.Small.{v} K := hK
  have hg' : IsCofinal g :=
    isCofinal_of_isCategoricalEquivalence (.of_categoricalEquivalences g hg)
  let T := (⊤_ SSet.{u})
  let : T.Quasicategory := (quasicategory_iff_of_isTerminal (𝟙 T) terminalIsTerminal).2
    ⟨innerFibrations.of_isIso _⟩
  let p : E ⟶ T := terminal.from E
  have hp : IsCocartesianFibration p := (isCocartesianFibration_iff_shared _).2
    (cocartesianFibrations_of_isTerminal p terminalIsTerminal)
  obtain ⟨s, hs, hcol⟩ := hE (g ≫ i)
  obtain ⟨b, hb, _, hb'⟩ := exists_relativeColimit_of_isCofinal_of_isCocartesianFibration
    p hp hg' i (terminal.from _) (terminalIsTerminal.hom_ext _ _)
    ⟨s, hs, terminalIsTerminal.hom_ext _ _, (isRelativeColimitDiagram_terminal_iff s).2 hcol⟩
  have hbcol := (isRelativeColimitDiagram_terminal_iff b).1 hb'
  obtain ⟨q, hq, hqb⟩ := exists_identityCone_of_dense P hP b hb
  exact ⟨_, IdentityColimit.isFinal_apex_of_identityCone_and_colimit_restriction (E := E) (K := J)
    q hq i b hqb hbcol⟩

open PointwiseKanExtension PresheafAmbient in
set_option backward.isDefEq.respectTransparency false in
/-- The original adjunction comma over each target vertex has a final vertex
under the printed local smallness and colimit preservation hypotheses. -/
theorem exists_final_originalPresheafComma
    (A : SSet.{u}) [A.Quasicategory] {D : SSet.{max (u+1) w}} [D.Quasicategory]
    (F : PresheafAmbient.presheaves.{u,w} A ⟶ D) (d : D _⦋0⦌)
    (hD : ∀ x z : D _⦋0⦌, IsEssentiallySmallSpace.{u} (HigherToposTheory.rightMappingSpace x z))
    (hF : PreservesSmallColimits.{u} F) :
    ∃ t : (relativeLink F (SSet.yonedaEquiv.symm d)) _⦋0⦌, IsFinal _ t := by
  let C := PresheafAmbient.presheaves.{u,w} A
  let S := ambientLift.{u,w}.obj ((SSet.uliftFunctor.{u + 1,u}).obj A)
  let y := yoneda.{u,w} A
  let P := representativeVertices.{u,w} A
  let E := relativeLink F (SSet.yonedaEquiv.symm d)
  let : E.Quasicategory := quasicategory_relativeLink _ _
  let : ((SSet.uliftFunctor.{u + 1,u}).obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let : S.Quasicategory := (quasicategory_ulift_iff ((SSet.uliftFunctor.{u + 1,u}).obj A)).2 inferInstance
  have hS : FunctorToTypes.Small.{u} S := fun n ↦
    small_of_injective (f := fun x : S.obj n ↦ (x.down.down : A.obj n))
      (ULift.down_injective.comp ULift.down_injective)
  have hI₀ : PreservesSmallColimits.{u} (𝟙 C) := by
    intro K _ c h
    exact (congrArg IsColimitDiagram (Category.comp_id c)).mpr h
  have hI : FullInclusionKanExtension.IsPointwiseLeftKan P (𝟙 C) :=
    isPointwiseLeftKan_of_preservesSmallColimits A hI₀
  have hFD : FullInclusionKanExtension.IsPointwiseLeftKan P F :=
    isPointwiseLeftKan_of_preservesSmallColimits A hF
  exact exists_final_of_essentiallySmall_dense _
    (admitsSmallColimits_presheafComma A F d hF)
    (pointwiseLeftKan_comma_of_density F d P hI hFD)
    (essentiallySmall_representativesOfComma y hS (categoricalEquivalences_yonedaCorestriction A) F d hD)


end

end HigherToposTheory
