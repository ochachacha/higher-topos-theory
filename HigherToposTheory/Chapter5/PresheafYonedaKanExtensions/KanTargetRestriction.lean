module

public import HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.PresheafYonedaSelfKan
public import HigherToposTheory.Chapter5.AdjunctionIntervalMappingProjection
import all HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.PresheafYonedaSelfKan
import all HigherToposTheory.Chapter4.GeneralLeftKanExtension
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
import all HigherToposTheory.Chapter4.FullSubcategoryComma
import all HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import all HigherToposTheory.Chapter5.QuasicategoryAdjunction
import all HigherToposTheory.Chapter5.AdjointKanExtension
import all HigherToposTheory.Chapter5.AdjunctionUnit
import all HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import all HigherToposTheory.Chapter4.GeneralLeftExtension
import HigherToposTheory.Chapter5.CocartesianCylinderComposition
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.CocartesianTriangleCancellation

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift lift_whiskerLeft comp_lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

open LeftKanExtension PointwiseKanExtension

set_option backward.isDefEq.respectTransparency false in
private theorem preimage_zeroFiber_top {Q : SSet.{u}} (p : Q ⟶ Δ[1])
    (P : ObjectProperty Q.HomotopyCategory) (h : zeroVertices p ≤ P) :
    ((fullSubcategory Q P).preimage (zeroFiberInclusion p)) = ⊤ := by
  apply top_unique
  rintro d x -
  exact (show fullSubcategory Q (zeroVertices p) ≤ fullSubcategory Q P from fun _ _ hx v ↦ h _ (hx v))
    _ (range_zeroFiberInclusion_le p _ ⟨x, rfl⟩)

/-- A full restriction which retains all time-zero vertices has the same
strict zero fiber, with its original projection. -/
def zeroFiberIso_restrictFullSubcategory {Q : SSet.{u}} (p : Q ⟶ Δ[1])
    (P : ObjectProperty Q.HomotopyCategory) (h : zeroVertices p ≤ P) :
    zeroFiber p ≅ zeroFiber ((fullSubcategory Q P).ι ≫ p) :=
  (Subcomplex.topIso (zeroFiber p)).symm ≪≫
    Subcomplex.eqToIso (preimage_zeroFiber_top p P h).symm ≪≫ fullSubcategoryCorrespondenceFiberIso p P 0

@[reassoc]
theorem zeroFiberIso_restrictFullSubcategory_hom_inclusion {Q : SSet.{u}} (p : Q ⟶ Δ[1])
    (P : ObjectProperty Q.HomotopyCategory) (h : zeroVertices p ≤ P) :
    (zeroFiberIso_restrictFullSubcategory p P h).hom ≫
      zeroFiberInclusion ((fullSubcategory Q P).ι ≫ p) ≫ (fullSubcategory Q P).ι =
    zeroFiberInclusion p := by
  simp [zeroFiberIso_restrictFullSubcategory, zeroFiberInclusion, Subcomplex.eqToIso,
    fullSubcategoryCorrespondenceFiberIso_hom_fst_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the time-one side of a pointwise extension through a full
subcategory preserves all the original comma colimit tests at retained vertices. -/
theorem IsLeftKanFromZeroFiber.restrictFullSubcategory {Q D : SSet.{u}}
    [Q.Quasicategory] [D.Quasicategory] {p : Q ⟶ Δ[1]} {F : Q ⟶ D}
    (hF : IsLeftKanFromZeroFiber p F) (P : ObjectProperty Q.HomotopyCategory)
    (h : zeroVertices p ≤ P) :
    IsLeftKanFromZeroFiber ((fullSubcategory Q P).ι ≫ p) ((fullSubcategory Q P).ι ≫ F) := by
  let i := (fullSubcategory Q P).ι
  let a := zeroFiberInclusion (i ≫ p)
  let b := zeroFiberInclusion p
  let e := zeroFiberIso_restrictFullSubcategory p P h
  let : (fullSubcategory Q P : SSet.{u}).Quasicategory := quasicategory_fullSubcategory P
  let : (zeroFiber p).Quasicategory := by
    let : (fullSubcategory Q (zeroVertices p) : SSet.{u}).Quasicategory := quasicategory_fullSubcategory _
    let : InnerFibration (zeroFiberIsoFullSubcategory p).hom := ⟨innerFibrations.of_isIso _⟩
    exact quasicategory_of_innerFibration (zeroFiberIsoFullSubcategory p).hom
  let : (zeroFiber (i ≫ p)).Quasicategory := by
    let : InnerFibration e.inv := ⟨innerFibrations.of_isIso _⟩
    exact quasicategory_of_innerFibration e.inv
  intro x
  let σ := SSet.yonedaEquiv.symm x
  let m := linkIsoFullSubcategory P a σ
  have w : b ≫ 𝟙 Q = e.hom ≫ (a ≫ i) := by
    rw [Category.comp_id]; exact (zeroFiberIso_restrictFullSubcategory_hom_inclusion p P h).symm
  let k := linkPostcomp w (Category.comp_id (σ ≫ i))
  have hk : categoricalEquivalences k := categoricalEquivalences_linkPostcomp w _
    (categoricalEquivalences.of_isIso _) (categoricalEquivalences.id_mem _)
  have hσ : SSet.yonedaEquiv.symm (i.app (op ⦋0⦌) x) = σ ≫ i := by
    apply SSet.yonedaEquiv.injective
    simp [σ]
  have h₀ : IsColimitDiagram (linkEvaluation b (σ ≫ i) ≫ F) := by
    rw [← hσ]; exact hF (i.app (op ⦋0⦌) x)
  have h₁ : IsColimitDiagram (linkEvaluation (a ≫ i) (σ ≫ i) ≫ F) := by
    apply (isColimitDiagram_restrict_iff
      (isCofinal_of_isCategoricalEquivalence (.of_categoricalEquivalences k hk)) _).2
    rw [← Category.assoc, linkPostcomp_evaluation w (Category.comp_id (σ ≫ i)), Category.comp_id]
    exact h₀
  have h₂ := (isColimitDiagram_restrict_iff (isCofinal_of_isIso m.hom) _).1 h₁
  rw [← Category.assoc, linkIsoFullSubcategory_evaluation, Category.assoc] at h₂
  exact h₂

open CartesianIntervalCorrespondence IntervalCorrespondence in
set_option backward.isDefEq.respectTransparency false in
/-- The actual adjunction unit cylinder extends to the corrected target by a
triangle whose second side is the selected target equivalence. -/
theorem exists_unitCylinderTriangle_of_targetEquivalence
    {A C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} {η : AdjunctionUnitTransformation f g} (hη : η.IsUnit)
    (j : A ⟶ C) (r : A ⟶ D) (hr : AreHomotopic (j ≫ f) r) :
    let M := correspondence g
    ∃ (H : M.Cylinder (j ≫ M.sourceInclusion) (r ≫ M.targetInclusion))
      (T : A ⊗ (Δ[2] : SSet.{u}) ⟶ M.total)
      (e : A ⊗ (Δ[1] : SSet.{u}) ⟶ D),
      (A ◁ stdSimplex.δ (2 : Fin 3)) ≫ T ≫ sourceCoordinate g = (j ▷ (Δ[1] : SSet.{u})) ≫ η.h ∧
      (A ◁ stdSimplex.δ (0 : Fin 3)) ≫ T = e ≫ M.targetInclusion ∧
      (A ◁ stdSimplex.δ (1 : Fin 3)) ≫ T = H.hom ∧
      (∀ x, IsCocartesianEdge M.projection (intervalEdge x ≫ H.hom)) ∧
      IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (curry e)))) := by
  let M := correspondence g
  let p := M.projection
  let : InnerFibration p := (isCartesianFibration_correspondence g).innerFibration
  let : M.total.Quasicategory := quasicategory_of_innerFibration p
  let : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
  obtain ⟨L, W, h₂, h₀, h₁, hL⟩ := exists_unitCylinder η
  have hLc := (isUnit_iff_cylinderComponent_isCocartesian η L W h₂ h₀ h₁).1 hη
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := (areHomotopic_iff_exists_equivalenceEdge _ _).1 hr
  rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at hθ₀ hθ₁
  let t : (Δ[1] : SSet.{u}) ⟶ (ihom A).obj D := SSet.yonedaEquiv.symm θ
  let : (functorSimplicialSet A D).Quasicategory := functorSimplicialSet_quasicategory A D
  let e := uncurry t
  have hconvert : SSet.yonedaEquiv (curry e) = θ := by
    dsimp only [e, t]
    rw [curry_uncurry, Equiv.apply_symm_apply]
  have he₀ : intervalFace A 0 ≫ e = j ≫ f := by
    apply (functionSpaceVertexEquiv _ _).injective
    have h := LeftExtension.curry_edge_face e (1 : Fin 2)
    rw [hconvert] at h
    exact h.symm.trans hθ₀
  have he₁ : intervalFace A 1 ≫ e = r := by
    apply (functionSpaceVertexEquiv _ _).injective
    have h := LeftExtension.curry_edge_face e (0 : Fin 2)
    rw [hconvert] at h
    exact h.symm.trans hθ₁
  let F := (j ▷ (Δ[1] : SSet.{u})) ≫ L.hom
  let G := e ≫ M.targetInclusion
  let σ := stdSimplex.σ (1 : Fin 2)
  have hσ₂ : stdSimplex.δ (2 : Fin 3) ≫ σ = 𝟙 _ := by
    exact (CosimplicialObject.δ_comp_σ_succ' stdSimplex (by rfl : (2 : Fin 3) = (1 : Fin 2).succ))
  have hσ₁ : stdSimplex.δ (1 : Fin 3) ≫ σ = 𝟙 _ := by
    exact CosimplicialObject.δ_comp_σ_self' stdSimplex (by rfl : (1 : Fin 3) = (1 : Fin 2).castSucc)
  have hσ₀ : stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
    apply stdSimplex_hom_ext_on_vertices
    intro x
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases i <;> rfl
  have hF₀ : intervalFace A 0 ≫ F = j ≫ M.sourceInclusion := by
    dsimp only [F]
    rw [← Category.assoc, PresheafUnitKan.precomposeIntervalFace, Category.assoc, L.atSource]
  have hF₁ : intervalFace A 1 ≫ F = j ≫ f ≫ M.targetInclusion := by
    dsimp only [F]
    rw [← Category.assoc, PresheafUnitKan.precomposeIntervalFace, Category.assoc, L.atTarget]
  have hG₀ : intervalFace A 0 ≫ G = j ≫ f ≫ M.targetInclusion := by
    dsimp only [G]
    rw [← Category.assoc, he₀, Category.assoc]
  have hG₁ : intervalFace A 1 ≫ G = r ≫ M.targetInclusion := by
    dsimp only [G]
    rw [← Category.assoc, he₁]
  have hpF : F ≫ p = snd A Δ[1] ≫ stdSimplex.δ (2 : Fin 3) ≫ σ := by
    dsimp only [F]
    rw [Category.assoc, L.over, CartesianMonoidalCategory.whiskerRight_snd, hσ₂, Category.comp_id]
  have hpG : G ≫ p = snd A Δ[1] ≫ stdSimplex.δ (0 : Fin 3) ≫ σ := by
    dsimp only [G]
    rw [Category.assoc, show M.targetInclusion ≫ p = SSet.const (stdSimplex.obj₀Equiv.symm 1) from
      targetInclusion_over M, hσ₀, SSet.comp_const, SSet.comp_const]
  have hFc (x : A _⦋0⦌) : IsCocartesianEdge p (intervalEdge x ≫ F) := by
    dsimp only [F]
    rw [← Category.assoc, PresheafUnitKan.precomposeIntervalEdge]
    exact hLc _
  have hGc (x : A _⦋0⦌) : IsCocartesianEdge p (intervalEdge x ≫ G) := by
    apply (isCocartesianEdge_iff_shared _ _).2
    apply LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct
    obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hθ
    have hx : intervalEdge x ≫ G = (t ≫ evalAtVertex x D) ≫ M.targetInclusion := by
      simpa only [Category.assoc, G, e, intervalEdge] using
        congrArg (· ≫ M.targetInclusion) (comp_evalAtVertex x t).symm
    rw [hx]
    exact ⟨(I.map (evalAtVertex x D ≫ M.targetInclusion)).ofEq (by
      rw [Category.assoc, SSet.yonedaEquiv_comp]; exact congrArg (fun z ↦ (evalAtVertex x D ≫ M.targetInclusion).app (op ⦋1⦌) z) (Equiv.apply_symm_apply SSet.yonedaEquiv θ).symm)⟩
  obtain ⟨T, hTp, hT₂, hT₀⟩ := exists_triangleCylinder p σ F G (hF₁.trans hG₀.symm) hpF hpG
  let H₀ := (A ◁ stdSimplex.δ (1 : Fin 3)) ≫ T
  have hH₀ : intervalFace A 0 ≫ H₀ = j ≫ M.sourceInclusion := by
    have h : intervalFace A 0 ≫ (A ◁ stdSimplex.δ (1 : Fin 3)) =
        intervalFace A 0 ≫ (A ◁ stdSimplex.δ (2 : Fin 3)) := by
      rw [intervalFace, lift_whiskerLeft, lift_whiskerLeft]
      congr 1
    dsimp only [H₀]
    rw [← Category.assoc, h, Category.assoc, hT₂, hF₀]
  have hH₁ : intervalFace A 1 ≫ H₀ = r ≫ M.targetInclusion := by
    have h : intervalFace A 1 ≫ (A ◁ stdSimplex.δ (1 : Fin 3)) =
        intervalFace A 1 ≫ (A ◁ stdSimplex.δ (0 : Fin 3)) := by
      rw [intervalFace, lift_whiskerLeft, lift_whiskerLeft]
      congr 1
    dsimp only [H₀]
    rw [← Category.assoc, h, Category.assoc, hT₀, hG₁]
  let H : M.Cylinder (j ≫ M.sourceInclusion) (r ≫ M.targetInclusion) :=
    ⟨H₀, by dsimp only [H₀]; rw [Category.assoc, hTp, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
      hσ₁, Category.comp_id], hH₀, hH₁⟩
  refine ⟨H, T, e, ?_, hT₀, rfl, ?_, ?_⟩
  · rw [← Category.assoc, hT₂]
    dsimp only [F]
    rw [Category.assoc, hL]
  · intro x
    let τ : (Δ[2] : SSet.{u}) ⟶ M.total := lift (SSet.const x) (𝟙 _) ≫ T
    have face (k : Fin 3) : stdSimplex.δ k ≫ τ = intervalEdge x ≫ (A ◁ stdSimplex.δ k) ≫ T := by
      calc
        stdSimplex.δ k ≫ τ = lift (SSet.const x) (stdSimplex.δ k) ≫ T := by
          dsimp only [τ]
          rw [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
        _ = _ := by
          rw [intervalEdge, ← Category.assoc]
          congr 1
    change IsCocartesianEdge p (intervalEdge x ≫ (A ◁ stdSimplex.δ (1 : Fin 3)) ≫ T)
    rw [← face]
    exact (isCocartesianEdge_iff_shared _ _).2
      ((isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first p τ
        (by rw [face, hT₂]; exact (isCocartesianEdge_iff_shared _ _).1 (hFc x))).1
          (by rw [face, hT₀]; exact (isCocartesianEdge_iff_shared _ _).1 (hGc x)))
  · rw [hconvert]; exact hθ

namespace SelectedKanTarget

open IntervalCorrespondence

variable {A B C D : SSet.{u}} (M : IntervalCorrespondence C D) (j : A ⟶ C) (k : B ⟶ D)

/-- Retain the whole strict zero fiber and restrict the one-fiber to the
literal image of the prescribed target map. -/
def targetProperty : ObjectProperty M.total.HomotopyCategory := fun x ↦
  zeroVertices M.projection x ∨ HomotopyCategory.objEquiv x ∈
    Set.range ((k ≫ M.targetInclusion).app (op ⦋0⦌))

abbrev shape := fullSubcategory M.total (targetProperty M k)

abbrev time := (shape M k).ι ≫ M.projection

theorem source_retained : zeroVertices M.projection ≤ targetProperty M k := fun _ ↦ Or.inl

private theorem targetInclusion_mono [IsIso M.target] : Mono M.targetInclusion := by
  let s : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))
  let : Mono s := (NatTrans.mono_iff_mono_app _).2 (fun d ↦ (mono_iff_injective _).2 (fun _ _ _ ↦
    stdSimplex.objEquiv.injective (SimplexCategory.eq_const_to_zero _ |>.trans
      (SimplexCategory.eq_const_to_zero _).symm)))
  change Mono (M.target ≫ pullback.fst M.projection s)
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem preimage_target [IsIso M.target] :
    (shape M k).preimage M.targetInclusion = fullVertexImage k := by
  rw [PointwiseKanExtension.fullSubcategory_preimage_eq]
  congr 1
  funext x
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
  have h₁ : M.projection.app (op ⦋0⦌) (M.targetInclusion.app (op ⦋0⦌) x) =
      stdSimplex.obj₀Equiv.symm (1 : Fin 2) :=
    ConcreteCategory.congr_hom (congr_app (CartesianIntervalCorrespondence.targetInclusion_over M) _) x
  have h₀ : ¬ zeroVertices M.projection (HomotopyCategory.mk (M.targetInclusion.app (op ⦋0⦌) x)) := by
    change ¬ M.projection.app (op ⦋0⦌) (M.targetInclusion.app (op ⦋0⦌) x) = stdSimplex.obj₀Equiv.symm (0 : Fin 2)
    rw [h₁]
    exact fun h ↦ (by decide : (1 : Fin 2) ≠ 0) (stdSimplex.obj₀Equiv.symm.injective h)
  let : Mono M.targetInclusion := targetInclusion_mono M
  have hinj := (mono_iff_injective (M.targetInclusion.app (op ⦋0⦌))).1 inferInstance
  apply propext
  change targetProperty M k (HomotopyCategory.mk (M.targetInclusion.app (op ⦋0⦌) x)) ↔
    x ∈ Set.range (k.app (op ⦋0⦌))
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨y, hy⟩ := h.resolve_left h₀
    exact ⟨y, hinj hy⟩
  · rintro ⟨y, rfl⟩
    exact Or.inr ⟨y, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The strict target fiber after the full target restriction. -/
def targetIso [IsIso M.target] :
    (fullVertexImage k : SSet.{u}) ≅ correspondenceFiber (time M k) 1 := by
  let s : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))
  let P := (shape M k).preimage (pullback.fst M.projection s)
  have he : P.preimage M.target = fullVertexImage k :=
    (Subcomplex.preimage_comp _ _ _).symm.trans (preimage_target M k)
  exact Subcomplex.eqToIso he.symm ≪≫ PresheafUnitKan.preimageIsoOfIso M.target P ≪≫
    fullSubcategoryCorrespondenceFiberIso M.projection (targetProperty M k) 1

/-- The restricted correspondence uses the two prescribed original parameter
categories to label the strict endpoint fibers. -/
abbrev correspondence [IsIso M.target]
    (hj : categoricalEquivalences j) (hk : categoricalEquivalences (toFullVertexImage k)) :
    IntervalCorrespondence A B where
  total := shape M k
  projection := time M k
  source := j ≫ M.source ≫ (zeroFiberIso_restrictFullSubcategory M.projection _ (source_retained M k)).hom
  target := toFullVertexImage k ≫ (targetIso M k).hom
  sourceEquivalence := categoricalEquivalences.comp_mem _ _ hj
    (categoricalEquivalences.comp_mem _ _ M.sourceEquivalence (categoricalEquivalences.of_isIso _))
  targetEquivalence := categoricalEquivalences.comp_mem _ _ hk (categoricalEquivalences.of_isIso _)

@[reassoc]
theorem correspondence_sourceInclusion [IsIso M.target]
    (hj : categoricalEquivalences j) (hk : categoricalEquivalences (toFullVertexImage k)) :
    (correspondence M j k hj hk).sourceInclusion ≫ (shape M k).ι = j ≫ M.sourceInclusion := by
  change (j ≫ M.source ≫ (zeroFiberIso_restrictFullSubcategory M.projection _ (source_retained M k)).hom) ≫
    zeroFiberInclusion (time M k) ≫ (shape M k).ι = _
  simp only [Category.assoc, zeroFiberIso_restrictFullSubcategory_hom_inclusion]

@[reassoc]
theorem correspondence_targetInclusion [IsIso M.target]
    (hj : categoricalEquivalences j) (hk : categoricalEquivalences (toFullVertexImage k)) :
    (correspondence M j k hj hk).targetInclusion ≫ (shape M k).ι = k ≫ M.targetInclusion := by
  simp only [correspondence, targetIso, IntervalCorrespondence.targetInclusion, Iso.trans_hom,
    Category.assoc, fullSubcategoryCorrespondenceFiberIso_hom_fst_assoc,
    PresheafUnitKan.preimageIsoOfIso, asIso_hom]
  simp [Subcomplex.eqToIso, toFullVertexImage_ι_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem range_cylinder_of_endpoints {T X : SSet.{u}} (P : ObjectProperty X.HomotopyCategory)
    (H : T ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (h : ∀ k : Fin 2, Subcomplex.range (intervalFace T k ≫ H) ≤ fullSubcategory X P) :
    Subcomplex.range H ≤ fullSubcategory X P := by
  apply range_le_fullSubcategory_of_vertices
  intro x
  let a := (fst T (Δ[1] : SSet.{u})).app (op ⦋0⦌) x
  let t := (snd T (Δ[1] : SSet.{u})).app (op ⦋0⦌) x
  let k := stdSimplex.obj₀Equiv t
  have ht : stdSimplex.obj₀Equiv.symm k = t := Equiv.symm_apply_apply _ _
  have hx : (intervalFace T k).app (op ⦋0⦌) a = x := by
    apply Prod.ext
    · change (fst T Δ[1]).app (op ⦋0⦌) ((intervalFace T k).app (op ⦋0⦌) a) = a
      exact ConcreteCategory.congr_hom (congr_app
        (CartesianMonoidalCategory.lift_fst (𝟙 T) (SSet.const (stdSimplex.obj₀Equiv.symm k))) (op ⦋0⦌)) a
    · change (snd T Δ[1]).app (op ⦋0⦌) ((intervalFace T k).app (op ⦋0⦌) a) = t
      exact (ConcreteCategory.congr_hom (congr_app
        (CartesianMonoidalCategory.lift_snd (𝟙 T) (SSet.const (stdSimplex.obj₀Equiv.symm k))) (op ⦋0⦌)) a).trans ht
  rw [← hx]
  exact (mem_fullSubcategory_obj_zero P _).1 (h k _ ⟨a, rfl⟩)

set_option backward.isDefEq.respectTransparency false in
private theorem range_transition {r : A ⟶ B}
    (H : M.Cylinder (j ≫ M.sourceInclusion) ((r ≫ k) ≫ M.targetInclusion)) :
    Subcomplex.range H.hom ≤ shape M k := by
  apply range_cylinder_of_endpoints
  intro n
  apply range_le_fullSubcategory_of_vertices
  fin_cases n
  · intro x
    change targetProperty M k (HomotopyCategory.mk ((intervalFace A 0 ≫ H.hom).app (op ⦋0⦌) x))
    rw [H.atSource]
    left
    have h := ConcreteCategory.congr_hom (congr_app (CartesianIntervalCorrespondence.sourceInclusion_over M) _)
      (j.app (op ⦋0⦌) x)
    exact h
  · intro x
    change targetProperty M k (HomotopyCategory.mk ((intervalFace A 1 ≫ H.hom).app (op ⦋0⦌) x))
    rw [H.atTarget]
    right
    exact ⟨r.app (op ⦋0⦌) x, rfl⟩

set_option backward.isDefEq.respectTransparency false in
private abbrev transition [IsIso M.target] (hj : categoricalEquivalences j)
    (hk : categoricalEquivalences (toFullVertexImage k)) {r : A ⟶ B}
    (H : M.Cylinder (j ≫ M.sourceInclusion) ((r ≫ k) ≫ M.targetInclusion)) :
    let R := correspondence M j k hj hk
    R.Cylinder R.sourceInclusion (r ≫ R.targetInclusion) where
  hom := Subcomplex.lift H.hom (range_transition M j k H)
  over := by
    change Subcomplex.lift H.hom (range_transition M j k H) ≫ (shape M k).ι ≫ M.projection = _
    rw [Subcomplex.lift_ι_assoc, H.over]
  atSource := by
    apply (cancel_mono (shape M k).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, H.atSource, correspondence_sourceInclusion]
  atTarget := by
    apply (cancel_mono (shape M k).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, H.atTarget]
    simp only [Category.assoc]
    exact congrArg (r ≫ ·) (correspondence_targetInclusion M j k hj hk).symm

private theorem transition_cocartesian [IsIso M.target] (hj : categoricalEquivalences j)
    (hk : categoricalEquivalences (toFullVertexImage k)) {r : A ⟶ B}
    (H : M.Cylinder (j ≫ M.sourceInclusion) ((r ≫ k) ≫ M.targetInclusion))
    (hH : ∀ x, IsCocartesianEdge M.projection (intervalEdge x ≫ H.hom)) (x : A _⦋0⦌) :
    IsCocartesianEdge (time M k) (intervalEdge x ≫ (transition M j k hj hk H).hom) := by
  apply cocartesianEdge_restrictFullSubcategory
  rw [Category.assoc, show (transition M j k hj hk H).hom ≫ (shape M k).ι = H.hom from
    Subcomplex.lift_ι _ (range_transition M j k H)]
  exact hH x

set_option backward.isDefEq.respectTransparency false in
private theorem cocartesianFibration_of_surjectiveSource (N : IntervalCorrespondence A B)
    [InnerFibration N.projection] (hS : Function.Surjective (N.source.app (op ⦋0⦌)))
    {r : A ⟶ B} (H : N.Cylinder N.sourceInclusion (r ≫ N.targetInclusion))
    (hH : ∀ x, IsCocartesianEdge N.projection (intervalEdge x ≫ H.hom)) :
    IsCocartesianFibration N.projection := by
  refine (isCocartesianFibration_iff_exists_isCocartesianEdge _).2 ⟨inferInstance, ?_⟩
  intro g x hx
  rcases intervalEdge_eq_id_or_const g with rfl | ⟨i, rfl⟩
  · let x₀ : (Δ[0] : SSet.{u}) ⟶ correspondenceFiber N.projection 0 :=
      pullback.lift x (𝟙 _) (by simpa only [Category.id_comp, stdSimplex.δ_one_eq_const,
        Category.comp_id] using hx)
    obtain ⟨c, hc⟩ := hS (SSet.yonedaEquiv x₀)
    have hy : (SSet.const c : (Δ[0] : SSet.{u}) ⟶ A) ≫ N.sourceInclusion = x := by
      have he : (SSet.const c : (Δ[0] : SSet.{u}) ⟶ A) ≫ N.source = x₀ := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
        exact hc
      change SSet.const c ≫ N.source ≫ pullback.fst _ _ = x
      rw [← Category.assoc, he, pullback.lift_fst]
    refine ⟨intervalEdge c ≫ H.hom, ?_, ?_, hH c⟩
    · rw [← Category.assoc, source_intervalEdge, Category.assoc, H.atSource, hy]
    · rw [Category.assoc, H.edge_over]
  · let v := SSet.yonedaEquiv x
    have hv : SSet.const v = x := by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    refine ⟨SSet.const v, ?_, ?_, (isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_const N.projection v)⟩
    · rwa [SSet.comp_const]
    · rw [SSet.const_comp]
      have hx' : x ≫ N.projection = SSet.const (stdSimplex.obj₀Equiv.symm i) := hx.trans (SSet.comp_const _ _)
      have h := congrArg SSet.yonedaEquiv hx'
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
      exact congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ (SSet.const z : (Δ[1] : SSet.{u}) ⟶ Δ[1])) h

set_option backward.isDefEq.respectTransparency false in
/-- An exact extension cylinder with target restricted to its specified full
image gives a left Kan extension along the original attaching map. -/
theorem exists_leftKanCylinder [IsIso M.source] [IsIso M.target] [InnerFibration M.projection]
    (hj : categoricalEquivalences j) (hjs : Function.Surjective (j.app (op ⦋0⦌)))
    (hk : categoricalEquivalences (toFullVertexImage k)) {r : A ⟶ B}
    (H : M.Cylinder (j ≫ M.sourceInclusion) ((r ≫ k) ≫ M.targetInclusion))
    (hH : ∀ x, IsCocartesianEdge M.projection (intervalEdge x ≫ H.hom))
    {X : SSet.{u}} [X.Quasicategory] (U : M.total ⟶ X)
    (hU : IsLeftKanFromZeroFiber M.projection U) :
    ∃ F : LeftExtensionCylinder r ⟶ X, IsLeftKanExtensionAlong F ∧
      LeftExtensionCylinder.prismIn r ≫ F = H.hom ≫ U ∧
      LeftExtensionCylinder.targetIn r ≫ F = (k ≫ M.targetInclusion) ≫ U := by
  let R := correspondence M j k hj hk
  let S := transition M j k hj hk H
  let i := (shape M k).ι
  let : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
  let : M.total.Quasicategory := quasicategory_of_innerFibration M.projection
  let : R.total.Quasicategory := quasicategory_fullSubcategory (targetProperty M k)
  have hInner : InnerFibration R.projection := ⟨innerFibrations.comp_mem _ _
    ((innerFibration_iff _).1 (innerFibration_fullSubcategory_ι (targetProperty M k)))
    (mem_innerFibrations M.projection)⟩
  let := hInner
  have hs : Function.Surjective (R.source.app (op ⦋0⦌)) :=
    ((ConcreteCategory.bijective_of_isIso ((zeroFiberIso_restrictFullSubcategory M.projection
      (targetProperty M k) (source_retained M k)).hom.app (op ⦋0⦌))).2).comp
      (((ConcreteCategory.bijective_of_isIso (M.source.app (op ⦋0⦌))).2).comp hjs)
  have hSc := transition_cocartesian M j k hj hk H hH
  have hp := cocartesianFibration_of_surjectiveSource R hs S hSc
  obtain ⟨v, hv, htime, hprism, htarget⟩ := R.exists_categoricalCylinderComparison hp S hSc
  refine ⟨v ≫ i ≫ U, ⟨⟨R.total, inferInstance, R.projection, v, hv, htime, i ≫ U, rfl,
    IsLeftKanFromZeroFiber.restrictFullSubcategory hU _ (source_retained M k)⟩⟩, ?_, ?_⟩
  · rw [← Category.assoc, hprism, ← Category.assoc]
    exact congrArg (· ≫ U) (Subcomplex.lift_ι _ (range_transition M j k H))
  · rw [← Category.assoc, htarget, ← Category.assoc]
    exact congrArg (· ≫ U) (correspondence_targetInclusion M j k hj hk)

end SelectedKanTarget


open IntervalCorrespondence CartesianIntervalCorrespondence in
set_option backward.isDefEq.respectTransparency false in
/-- A pointwise dense source and a fully faithful target comparison give the
actual restricted unit-induced Kan extension. -/
theorem exists_leftKanExtension_of_fullImages
    {A B C D X : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [X.Quasicategory]
    {F : C ⟶ D} {G : D ⟶ C} {η : AdjunctionUnitTransformation F G} (hη : η.IsUnit)
    (j : A ⟶ C) (k : B ⟶ D) (f' : A ⟶ B)
    (hj₀ : categoricalEquivalences (toFullVertexImage j))
    (hk₀ : categoricalEquivalences (toFullVertexImage k))
    (hSquare : AreHomotopic (j ≫ F) (f' ≫ k)) (H : C ⟶ X)
    (hH : FullInclusionKanExtension.IsPointwiseLeftKan
      (fun x ↦ HomotopyCategory.objEquiv x ∈ Set.range (j.app (op ⦋0⦌))) H) :
    ∃ e : LeftExtension f' (j ≫ H), e.target = k ≫ G ≫ H ∧ e.IsLeftKan := by
  let P : ObjectProperty C.HomotopyCategory :=
    fun x ↦ HomotopyCategory.objEquiv x ∈ Set.range (j.app (op ⦋0⦌))
  let q := (fullVertexImage j).ι
  let j₀ := toFullVertexImage j
  let M := correspondence G
  let W := PresheafUnitKan.selectedCorrespondence G P
  let i := (PresheafUnitKan.selected G P).ι
  let U := i ≫ sourceCoordinate G ≫ H
  have hjs := surjective_toFullVertexImage_vertices j
  obtain ⟨L, T, e, hT₂, hT₀, hT₁, hLc, heIso⟩ := exists_unitCylinderTriangle_of_targetEquivalence
    hη j (f' ≫ k) hSquare
  have hrange : Subcomplex.range L.hom ≤ PresheafUnitKan.selected G P := by
    apply SelectedKanTarget.range_cylinder_of_endpoints
    intro n
    apply range_le_fullSubcategory_of_vertices
    fin_cases n
    · intro x
      change PresheafUnitKan.selectedProperty G P (HomotopyCategory.mk
        ((intervalFace A 0 ≫ L.hom).app (op ⦋0⦌) x))
      rw [L.atSource]
      right
      rw [mapHomotopyCategory_obj_mk]
      change P (HomotopyCategory.mk (((j ≫ M.sourceInclusion) ≫ sourceCoordinate G).app (op ⦋0⦌) x))
      rw [Category.assoc, sourceInclusion_sourceCoordinate, Category.comp_id]
      exact ⟨x, rfl⟩
    · intro x
      change PresheafUnitKan.selectedProperty G P (HomotopyCategory.mk
        ((intervalFace A 1 ≫ L.hom).app (op ⦋0⦌) x))
      rw [L.atTarget]
      apply PresheafUnitKan.selected_timeOne
      change M.projection.app (op ⦋0⦌) (M.targetInclusion.app (op ⦋0⦌) ((f' ≫ k).app (op ⦋0⦌) x)) = _
      exact PresheafUnitKan.projection_target G _
  let L' : W.Cylinder (j₀ ≫ W.sourceInclusion) ((f' ≫ k) ≫ W.targetInclusion) :=
    { hom := Subcomplex.lift L.hom hrange
      over := by
        change Subcomplex.lift L.hom hrange ≫ i ≫ M.projection = _
        rw [Subcomplex.lift_ι_assoc, L.over]
      atSource := by
        apply (cancel_mono i).1
        rw [Category.assoc, Subcomplex.lift_ι, L.atSource, Category.assoc]
        change j ≫ M.sourceInclusion = j₀ ≫ W.sourceInclusion ≫ i
        rw [PresheafUnitKan.selectedCorrespondence_sourceInclusion, ← Category.assoc]
        exact congrArg (· ≫ M.sourceInclusion) (toFullVertexImage_ι j).symm
      atTarget := by
        apply (cancel_mono i).1
        rw [Category.assoc, Subcomplex.lift_ι, L.atTarget, Category.assoc]
        exact congrArg ((f' ≫ k) ≫ ·) (PresheafUnitKan.selectedCorrespondence_targetInclusion G P).symm }
  have hLc' (x : A _⦋0⦌) :
      IsCocartesianEdge W.projection (intervalEdge x ≫ L'.hom) := by
    apply cocartesianEdge_restrictFullSubcategory
    rw [Category.assoc, show L'.hom ≫ i = L.hom from Subcomplex.lift_ι _ hrange]
    exact hLc x
  let : InnerFibration M.projection := (isCartesianFibration_correspondence G).innerFibration
  let : InnerFibration W.projection := ⟨innerFibrations.comp_mem _ _
    ((innerFibration_iff _).1 (innerFibration_fullSubcategory_ι (PresheafUnitKan.selectedProperty G P)))
    (mem_innerFibrations M.projection)⟩
  let : IsIso W.source := inferInstanceAs (IsIso (PresheafUnitKan.selectedSourceIso G P).hom)
  let : IsIso W.target := inferInstanceAs (IsIso (PresheafUnitKan.selectedTargetIso G P).hom)
  have hU : IsLeftKanFromZeroFiber W.projection U :=
    PresheafUnitKan.isLeftKanFromZeroFiber_selected G P H
      hH
  obtain ⟨V, hV, hprism, htarget⟩ := SelectedKanTarget.exists_leftKanCylinder W j₀ k
    hj₀ hjs hk₀ L' hLc' U hU
  have hv : LeftExtensionCylinder.sourceIn f' ≫ V = j ≫ H := by
    rw [LeftExtensionCylinder.sourceIn, Category.assoc, hprism, ← Category.assoc]
    change (intervalFace A 0 ≫ L'.hom) ≫ U = _
    rw [L'.atSource]
    change (j₀ ≫ W.sourceInclusion) ≫ i ≫ sourceCoordinate G ≫ H = j ≫ H
    have hs : W.sourceInclusion ≫ i = q ≫ M.sourceInclusion :=
      PresheafUnitKan.selectedCorrespondence_sourceInclusion G P
    rw [Category.assoc, ← Category.assoc W.sourceInclusion, hs,
      Category.assoc, ← Category.assoc M.sourceInclusion,
      show M.sourceInclusion ≫ sourceCoordinate G = 𝟙 C from sourceInclusion_sourceCoordinate G,
      Category.id_comp, ← Category.assoc]
    exact congrArg (· ≫ H) (toFullVertexImage_ι j)
  let e' := LeftExtension.ofCylinder V hv
  refine ⟨e', ?_, ?_⟩
  · dsimp only [e']
    rw [LeftExtension.ofCylinder_target, htarget]
    change (k ≫ W.targetInclusion) ≫ i ≫ sourceCoordinate G ≫ H = k ≫ G ≫ H
    have ht : W.targetInclusion ≫ i = M.targetInclusion :=
      PresheafUnitKan.selectedCorrespondence_targetInclusion G P
    rw [Category.assoc, ← Category.assoc W.targetInclusion, ht, ← Category.assoc M.targetInclusion,
      show M.targetInclusion ≫ sourceCoordinate G = G from targetInclusion_sourceCoordinate G]
  · have ht := congrArg Subtype.val ((LeftExtension.cylinderEquiv (δ := f') (f := j ≫ H)).apply_symm_apply ⟨V, hv⟩)
    change IsLeftKanExtensionAlong e'.toCylinder
    change e'.toCylinder = V at ht
    rw [ht]
    exact hV


/-- The corrected composite in HTT 5.2.6.7 with the literal source and target
Yoneda functors at the presheaf universe. -/
theorem exists_printedRestriction_leftKanExtension
    {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] (f : A ⟶ B)
    {X : SSet.{u+1}} [X.Quasicategory] (H : presheaves A ⟶ X)
    (hH : PresheafUniversalProperty.PreservesSmallColimits H) :
    ∃ e : LeftExtension ((SSet.uliftFunctor.{u+1,u}).map f) (printedYonedaEmbedding A ≫ H),
      e.target = printedYonedaEmbedding B ≫ presheaves.restrict f ≫ H ∧ e.IsLeftKan :=
  exists_leftKanExtension_of_fullImages (presheaves.pushforwardUnit_isUnit f)
    (printedYonedaEmbedding A) (printedYonedaEmbedding B) ((SSet.uliftFunctor.{u+1,u}).map f)
    (fullVertexImage_equivalence _ (printedYonedaEmbedding_isFullyFaithful A)).categoricalEquivalences
    (fullVertexImage_equivalence _ (printedYonedaEmbedding_isFullyFaithful B)).categoricalEquivalences
    (printedYonedaSquare_for_restrictionKan f) H
    (PresheafUniversalProperty.isPointwiseLeftKan_of_preservesSmallColimits A hH)

end

end HigherToposTheory
