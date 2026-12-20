module

public import HigherToposTheory.Chapter5.FullyFaithfulPresheafFunctors
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter5.YonedaColimitGeneration
import all HigherToposTheory.Chapter5.FullyFaithfulPresheafFunctors
import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter3.MarkedCartesianMappingSimplexEquivalence
import LeanFormalizations.Quasicategories.CategoricalBrownFactorization

/-!
# Equivalence with presheaves from completely compact generators

[HTT Corollary 5.1.6.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=351).
The original colimit-preserving functor is an equivalence precisely when its
Yoneda restriction is fully faithful and its images are completely compact
objects which generate the target under small colimits.
-/

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe s u v w

namespace HigherToposTheory

noncomputable section

open PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open IndAmbient (descendCone liftCone liftCone_descendCone shrinkLiftIso)
open scoped CategoryTheory.Prod

private theorem essentialImage_closedUnderIso {B C : SSet.{v}} (F : B ⟶ C)
    {x y : C.HomotopyCategory} (e : x ≅ y) :
    essentialImageProperty F x → essentialImageProperty F y := by
  rintro ⟨z, ⟨i⟩⟩
  exact ⟨z, ⟨i ≪≫ e⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem equivalence_toEssentialImage {B C : SSet.{v}} [B.Quasicategory] [C.Quasicategory]
    {F : B ⟶ C} (hF : SimplicialMap.IsFullyFaithful F) :
    SSet.categoricalEquivalences (toEssentialImage F) := by
  let i := (essentialImageSubcategory F).ι
  let q := toEssentialImage F
  have hi := isFullyFaithful_fullSubcategory_ι (C := C) (essentialImageProperty F)
  have hqFF : SimplicialMap.IsFullyFaithful q :=
    (SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory q).2 fun x y ↦ by
      have := isIso_hMap_of_fullyFaithful i hi (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y)
      apply (isIso_comp_right_iff _
        (homotopyHomMap i (x := q.app (op ⦋0⦌) x) (y := q.app (op ⦋0⦌) y) rfl rfl)).1
      change IsIso (homotopyHomMap q (x := x) (y := y) rfl rfl ≫
        homotopyHomMap i (x := q.app (op ⦋0⦌) x) (y := q.app (op ⦋0⦌) y) rfl rfl)
      have hh : IsIso (homotopyHomMap (q ≫ i) (x := x) (y := y) rfl rfl) := by
        exact (congrArg (fun f : B ⟶ C ↦
          IsIso (homotopyHomMap f (x := x) (y := y) rfl rfl)) (toEssentialImage_ι F)).mpr
          (isIso_hMap_of_fullyFaithful F hF x y)
      have hm : homotopyHomMap (q ≫ i) (x := x) (y := y) rfl rfl =
          homotopyHomMap q (x := x) (y := y) rfl rfl ≫
          homotopyHomMap i (x := q.app (op ⦋0⦌) x) (y := q.app (op ⦋0⦌) y) rfl rfl :=
        (homotopyHomMap_comp q i _ rfl rfl rfl rfl rfl rfl rfl).symm
      exact (congrArg (fun m ↦ IsIso m) hm).mp hh
  apply (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences q).1
  refine (SimplicialMap.isGeometricEquivalence_iff q).2 ⟨hqFF, ?_⟩
  obtain ⟨hiFF⟩ := hi.ordinary
  change (SSet.mapHomotopyCategory q).EssSurj
  constructor
  intro z
  induction z using SSet.HomotopyCategory.rec with
  | mk z =>
    obtain ⟨b, ⟨e⟩⟩ := (mem_fullSubcategory_obj_zero (essentialImageProperty F) z.val).1 z.property
    have hh : SSet.mapHomotopyCategory q ⋙ SSet.mapHomotopyCategory i = SSet.mapHomotopyCategory F := by
      exact (congrArg Cat.Hom.toFunctor ((SSet.hoFunctor.map_comp q i).symm)).trans
        (congrArg SSet.mapHomotopyCategory (toEssentialImage_ι F))
    exact ⟨b, ⟨hiFF.preimageIso (eqToIso (Functor.congr_obj hh b) ≪≫ e)⟩⟩

private theorem colimitConeApex_postcomp {K B C : SSet.{v}}
    (c : simplicialRightCone K ⟶ B) (f : B ⟶ C) :
    colimitConeApex (c ≫ f) = f.app (op ⦋0⦌) (colimitConeApex c) := by
  change SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ (c ≫ f)) = _
  rw [← Category.assoc, SSet.yonedaEquiv_comp]
  rfl

private def colimitApexIso {K C : SSet.{v}} [C.Quasicategory] {d : K ⟶ C}
    (b c : simplicialRightCone K ⟶ C)
    (hb : simplicialRightConeDiagram.app K ≫ b = d)
    (hc : simplicialRightConeDiagram.app K ≫ c = d)
    (hb' : IsColimitDiagram b) (hc' : IsColimitDiagram c) :
    HomotopyCategory.mk (colimitConeApex b) ≅ HomotopyCategory.mk (colimitConeApex c) := by
  let bv := (simplicialUndercategoryVertexEquiv d).symm ⟨b, hb⟩
  let cv := (simplicialUndercategoryVertexEquiv d).symm ⟨c, hc⟩
  have h (q : simplicialRightCone K ⟶ C) (hq : simplicialRightConeDiagram.app K ≫ q = d)
      (hq' : IsColimitDiagram q) :
      IsInfinityColimit d ((simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩) := by
    apply (isInfinityColimit_iff_isColimitDiagram d _).2
    rwa [Equiv.apply_symm_apply]
  have hbv := (h b hb hb').isHInitial.isInitial_homotopyCategory.some
  have hcv := (h c hc hc').isHInitial.isInitial_homotopyCategory.some
  let p := simplicialUndercategoryProjection d
  have hp (q : simplicialRightCone K ⟶ C) (hq : simplicialRightConeDiagram.app K ≫ q = d) :
      p.app (op ⦋0⦌) ((simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩) = colimitConeApex q := by
    change _ = SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ q)
    rw [simplicialUndercategoryVertexEquiv_symm_apply, ← SSet.yonedaEquiv_comp]
    change SSet.yonedaEquiv ((simplicialUndercategoryHomEquiv d _).symm ⟨q, hq⟩ ≫
      simplicialUndercategoryProjection d) = _
    rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
  exact eqToIso (congrArg HomotopyCategory.mk (hp b hb).symm) ≪≫
    (SSet.mapHomotopyCategory p).mapIso (hbv.uniqueUpToIso hcv) ≪≫
    eqToIso (congrArg HomotopyCategory.mk (hp c hc))

set_option backward.isDefEq.respectTransparency false in
private theorem exists_colimit_with_apex_in_essentialImage
    {K B C : SSet.{v}} [B.Quasicategory] [C.Quasicategory]
    [FunctorToTypes.Small.{s} K] {F : B ⟶ C}
    (hB : AdmitsSmallColimits.{s} B) (hF : PreservesSmallColimits.{s} F)
    (hFF : SimplicialMap.IsFullyFaithful F) (d : K ⟶ C)
    (hd : ∀ k : K _⦋0⦌, essentialImageProperty F (HomotopyCategory.mk (d.app (op ⦋0⦌) k))) :
    ∃ c : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c ∧
      essentialImageProperty F (HomotopyCategory.mk (colimitConeApex c)) := by
  let D : SSet.{v} := essentialImageSubcategory F
  let i : D ⟶ C := (essentialImageSubcategory F).ι
  let f : B ⟶ D := toEssentialImage F
  let d' : K ⟶ D := Subcomplex.lift d (range_le_fullSubcategory_of_vertices _ d hd)
  have hf : f ≫ i = F := toEssentialImage_ι F
  have hd' : d' ≫ i = d := Subcomplex.lift_ι _ _
  obtain ⟨W, hW, a, r, t, har, hat, hr, ht⟩ := (equivalence_toEssentialImage hFF).exists_brownFactorization
  let : W.Quasicategory := hW
  have hA : SSet.categoricalEquivalences a :=
    SSet.categoricalEquivalences.of_postcomp a r
      (SSet.categoricalEquivalence_of_rlp_monomorphisms hr)
      (har.symm ▸ SSet.categoricalEquivalences.id_mem B)
  have hAR : AreHomotopic (r ≫ a) (𝟙 W) := by
    apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    apply (hA W).injective
    rw [pre_functionSpaceIsoClass, pre_functionSpaceIsoClass, ← Category.assoc, har,
      Category.id_comp, Category.comp_id]
  have hRT : AreHomotopic (r ≫ F) (t ≫ i) := by
    have h := hAR.comp_right (t ≫ i)
    have hat' : a ≫ t = f := hat
    rw [Category.assoc, ← Category.assoc a, hat', hf, Category.id_comp] at h
    exact h
  let init := initial.to K
  let sq : CommSq (initial.to W) init t d' := ⟨initial.hom_ext _ _⟩
  have : HasLiftingProperty init t := ht init (show Mono init from inferInstance)
  let dk := sq.lift
  have hdk : dk ≫ t = d' := sq.fac_right
  obtain ⟨b, hb, hb'⟩ := hB (dk ≫ r)
  let j := simplicialRightConeDiagram.app K
  let sq' : CommSq dk j r b := ⟨hb.symm⟩
  have : HasLiftingProperty j r := hr j (mono_rightConeInclusion K)
  let c := (sq'.lift ≫ t) ≫ i
  have he : c = sq'.lift ≫ t ≫ i := Category.assoc _ _ _
  refine ⟨c, ?_, ?_, ?_⟩
  · change j ≫ (sq'.lift ≫ t) ≫ i = d
    rw [← Category.assoc j, ← Category.assoc j, sq'.fac_left, hdk, hd']
  · rw [he, ← isColimitDiagram_comp_iff_of_areHomotopic hRT]
    rw [← Category.assoc, sq'.fac_right]
    exact hF b hb'
  · rw [colimitConeApex_postcomp]
    exact (mem_fullSubcategory_obj_zero (essentialImageProperty F) _).1
      (colimitConeApex (sq'.lift ≫ t)).property

public section

set_option backward.isDefEq.respectTransparency false in
/-- If the original functor is fully faithful and preserves small colimits, its
essential image contains the apex of every colimit of a diagram in the image. -/
theorem essentialImage_colimitApex
    {K B C : SSet.{v}} [B.Quasicategory] [C.Quasicategory]
    [FunctorToTypes.Small.{s} K] {F : B ⟶ C}
    (hB : AdmitsSmallColimits.{s} B) (hF : PreservesSmallColimits.{s} F)
    (hFF : SimplicialMap.IsFullyFaithful F) (c : simplicialRightCone K ⟶ C)
    (hc : IsColimitDiagram c)
    (h : ∀ k : K _⦋0⦌, essentialImageProperty F
      (HomotopyCategory.mk ((colimitConeDiagram c).app (op ⦋0⦌) k))) :
    essentialImageProperty F (HomotopyCategory.mk (colimitConeApex c)) := by
  obtain ⟨b, hb, hb', hb''⟩ :=
    exists_colimit_with_apex_in_essentialImage (K := K) hB hF hFF (colimitConeDiagram c) h
  exact essentialImage_closedUnderIso F (colimitApexIso b c hb rfl hb' hc) hb''

set_option backward.isDefEq.respectTransparency false in
/-- Presheaves valued in small spaces admit small colimits in the common ambient universe. -/
theorem PresheafAmbient.admitsSmallColimits_presheaves (A : SSet.{u}) :
    AdmitsSmallColimits.{u} (PresheafAmbient.presheaves.{u, w} A) := by
  intro K hK d
  let : FunctorToTypes.Small.{u + 1} K := fun j ↦ by
    let : Small.{u} (K.obj j) := hK j
    exact Small.mk' ((equivShrink (K.obj j)).trans Equiv.ulift.{u + 1}.symm)
  let J := FunctorToTypes.shrink.{u + 1} K
  let e := shrinkLiftIso.{u + 1, w} K
  let : FunctorToTypes.Small.{u} J := fun j ↦
    small_of_injective ((e.app j).toEquiv.injective.comp ULift.up_injective)
  let L := PresheafAmbient.ambientLift.{u, w}
  let F := fullyFaithfulSSetULift.{u + 1,w}
  let d₀ := F.preimage (e.hom ≫ d)
  obtain ⟨b, hb, hb'⟩ := exists_colimitDiagram_functorSpaces d₀
  let c := simplicialRightConeFunctor.map e.inv ≫ liftCone.{u + 1,w} b
  refine ⟨c, ?_, ?_⟩
  · change simplicialRightConeDiagram.app K ≫
        simplicialRightConeFunctor.map e.inv ≫ liftCone.{u + 1,w} b = d
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality e.inv, Category.assoc,
      IndAmbient.liftCone_diagram, hb]
    change e.inv ≫ L.map (F.preimage (e.hom ≫ d)) = d
    rw [F.map_preimage, Iso.inv_hom_id_assoc]
  · exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.inv) _).1
      ((IndAmbient.isColimitDiagram_liftCone_iff.{u + 1,w} b).2 hb')

end

set_option backward.isDefEq.respectTransparency false in
private theorem isCompletelyCompact_ambientYonedaVertex {A : SSet.{u}} (a : A _⦋0⦌) :
    IsCompletelyCompact.{u, max (u+1) w}
      (C := PresheafAmbient.presheaves.{u,w} A) (ULift.up (printedYonedaVertex a)) := by
  let x := printedYonedaVertex a
  let B := PresheafAmbient.presheaves.{u,w} A
  let z : B _⦋0⦌ := ULift.up x
  intro K hK c hc
  apply (fixedSource_colimit_lift_iff z c).1
  let : FunctorToTypes.Small.{u + 1} K := fun j ↦ by
    let : Small.{u} (K.obj j) := hK j
    exact Small.mk' ((equivShrink (K.obj j)).trans Equiv.ulift.{u + 1}.symm)
  let J := FunctorToTypes.shrink.{u + 1} K
  let e := shrinkLiftIso.{u + 1, w} K
  let : FunctorToTypes.Small.{u} J := fun j ↦
    small_of_injective ((e.app j).toEquiv.injective.comp ULift.up_injective)
  let t := simplicialRightConeFunctor.map e.hom
  let b := descendCone.{u + 1,w} (t ≫ c)
  have hb : liftCone.{u + 1,w} b = t ≫ c := liftCone_descendCone _
  have hb' : IsColimitDiagram b := (IndAmbient.isColimitDiagram_liftCone_iff b).1
    (hb.symm ▸ (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) c).1 hc)
  have hg := IndAmbient.geometric_pullback_liftCone (fixedSourceArrowsTarget x)
    b _ (IndAmbient.liftFixedSourceIso.{u+1,w} x) (IndAmbient.liftFixedSourceIso_target.{u+1,w} x)
    (isCompletelyCompact_printedYonedaVertex a b hb')
  let f := printedCovariantYonedaRestriction z
  let r := SSet.uliftFunctor.{max (u+1) w + 1,max (u+1) w}.map e.hom
  have hh := (fixedSource_colimit_lift_iff z (liftCone.{u + 1,w} b)).2 hg
  have hNat : simplicialRightConeFunctor.map r ≫ liftCone.{max (u+1) w,max (u+1) w + 1} c =
      liftCone.{max (u+1) w,max (u+1) w + 1} (t ≫ c) :=
    IndAmbient.liftCone_naturality e.hom c
  rw [hb, ← hNat] at hh
  change IsColimitDiagram (liftCone.{max (u+1) w,max (u+1) w + 1} c ≫ f)
  apply (isColimitDiagram_restrict_iff (isCofinal_of_isIso r)
    (liftCone.{max (u+1) w,max (u+1) w + 1} c ≫ f)).2
  change IsColimitDiagram (simplicialRightConeFunctor.map r ≫
    (liftCone.{max (u+1) w,max (u+1) w + 1} c ≫ f))
  rw [← Category.assoc]
  exact hh

set_option backward.isDefEq.respectTransparency false in
private theorem isCompletelyCompact_of_image
    {B C : SSet.{v}} [B.Quasicategory] [C.Quasicategory] {f : B ⟶ C}
    (hff : SimplicialMap.IsFullyFaithful f) (hf : PreservesSmallColimits.{s} f)
    {x : B _⦋0⦌} (hx : IsCompletelyCompact.{s} (f.app (op ⦋0⦌) x)) :
    IsCompletelyCompact.{s} x := by
  intro K hK c hc
  let p := fixedSourceArrowsTarget x
  let p' := fixedSourceArrowsTarget (f.app (op ⦋0⦌) x)
  let m := pullbackComparison (fixedSourceMap_target f x) c (c ≫ f) rfl
  let P := (Over.pullback c).obj (Over.mk p)
  let Q := (Over.pullback (c ≫ f)).obj (Over.mk p')
  have hp : leftFibrations P.hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback p c) (leftFibrations_fixedSourceArrowsTarget x)
  have hq : leftFibrations Q.hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback p' (c ≫ f)) (leftFibrations_fixedSourceArrowsTarget _)
  have h := LeftFibrationCovariantZigzag.of_vertexFibres m hp hq fun k ↦ by
    dsimp only [m]
    rw [geometric_pullbackComparison_vertex_iff, geometric_fixedSourceMap_fibre_iff]
    exact simplicialGeometricWeakEquivalences_of_homotopyInverse
      ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap f).1 hff x _)
  have he := h.geometric_restriction_iff (simplicialRightConeDiagram.app K)
  rw [Over.mapPullbackAdj_counit_app, Over.mapPullbackAdj_counit_app] at he
  exact he.2 (hx (c ≫ f) (hf c hc))

set_option backward.isDefEq.respectTransparency false in
private theorem isCompletelyCompact_image_of_equivalence
    {B C : SSet.{v}} [B.Quasicategory] [C.Quasicategory] {f : B ⟶ C}
    (hf : SSet.categoricalEquivalences f) {x : B _⦋0⦌} (hx : IsCompletelyCompact.{s} x) :
    IsCompletelyCompact.{s} (f.app (op ⦋0⦌) x) := by
  obtain ⟨g, hfg, hgf⟩ := (SSet.categoricalEquivalences_iff_exists_inverse f).1 hf
  have hg := (SSet.categoricalEquivalences_iff_exists_inverse g).2 ⟨f, hgf, hfg⟩
  have hHom := (areHomotopic_iff_functionSpaceIsoClass_eq (f ≫ g) (𝟙 B)).2 hfg
  obtain ⟨e⟩ := hHom
  rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at e
  have ee := (SSet.mapHomotopyCategory (evalAtVertex x B)).mapIso e
  change HomotopyCategory.mk ((evalAtVertex x B).app (op ⦋0⦌) (functionSpaceVertexEquiv B B (f ≫ g))) ≅
    HomotopyCategory.mk ((evalAtVertex x B).app (op ⦋0⦌) (functionSpaceVertexEquiv B B (𝟙 B))) at ee
  rw [eval_functionSpaceVertex, eval_functionSpaceVertex] at ee
  have hg' : PreservesSmallColimits.{s} g := fun {K} _ c hc ↦
    (isColimitDiagram_comp_iff_of_categoricalEquivalences (K := K) hg c).2 hc
  have hx' : IsCompletelyCompact.{s} (g.app (op ⦋0⦌) (f.app (op ⦋0⦌) x)) :=
    (isCompletelyCompact_iff_of_iso.{s,v} ee).2 hx
  intro K hK c hc
  exact isCompletelyCompact_of_image.{s,v} (f := g)
    (SimplicialMap.isGeometricEquivalence_iff g |>.1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences g hg)).1
    hg' hx' (K := K) c hc

private theorem colimitConeApex_eq_app {K C : SSet.{v}} (c : simplicialRightCone K ⟶ C) :
    colimitConeApex c = c.app (op ⦋0⦌) (simplicialRightConeVertex K) :=
  SSet.yonedaEquiv_comp _ _

set_option backward.isDefEq.respectTransparency false in
private theorem factor_cone_of_mem_apex {K C : SSet.{v}}
    {P : ObjectProperty C.HomotopyCategory} (p : K ⟶ (fullSubcategory C P : SSet.{v}))
    (c : simplicialRightCone K ⟶ C)
    (hd : simplicialRightConeDiagram.app K ≫ c = p ≫ (fullSubcategory C P).ι)
    (hc : P (HomotopyCategory.mk (colimitConeApex c))) :
    ∃ c' : simplicialRightCone K ⟶ (fullSubcategory C P : SSet.{v}),
      simplicialRightConeDiagram.app K ≫ c' = p ∧ c' ≫ (fullSubcategory C P).ι = c := by
  let i := (fullSubcategory C P).ι
  have hl : SSet.Subcomplex.range (simplicialJoinInl K Δ[0] ≫ c) ≤ fullSubcategory C P := by
    change SSet.Subcomplex.range (simplicialRightConeDiagram.app K ≫ c) ≤ _
    rw [hd]
    exact range_le_fullSubcategory_of_vertices P _ fun k ↦
      (mem_fullSubcategory_obj_zero P _).1 (p.app (op ⦋0⦌) k).property
  have hr : SSet.Subcomplex.range (simplicialJoinInr K Δ[0] ≫ c) ≤ fullSubcategory C P := by
    apply range_le_fullSubcategory_of_vertices P
    intro k
    have hk : k = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{v})) :=
      SSet.stdSimplex.obj₀Equiv.injective ((inferInstance : Subsingleton (Fin 1)).elim _ _)
    rw [hk, ← SSet.yonedaEquiv_comp, Category.id_comp]
    exact hc
  let q := Subcomplex.lift c (simplicialJoin_range_le_fullSubcategory P c hl hr)
  have hq : q ≫ i = c := Subcomplex.lift_ι _ _
  refine ⟨q, (cancel_mono i).1 ?_, hq⟩
  rw [Category.assoc, hq, hd]

public section

set_option backward.isDefEq.respectTransparency false in
/-- The specified ambient colimit cone factors through the original essential
image, including its supplied restriction to the indexing diagram. -/
theorem essentialImage_isStableUnderSmallColimits
    {B C : SSet.{v}} [B.Quasicategory] [C.Quasicategory] {F : B ⟶ C}
    (hB : AdmitsSmallColimits.{s} B) (hF : PreservesSmallColimits.{s} F)
    (hFF : SimplicialMap.IsFullyFaithful F) :
    IsStableUnderSmallColimits.{s} (essentialImageProperty F) := by
  intro K hK p c hd hc
  apply factor_cone_of_mem_apex p c hd
  apply essentialImage_colimitApex (K := K) hB hF hFF c hc
  intro k
  change essentialImageProperty F (HomotopyCategory.mk ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k))
  rw [hd]
  exact (mem_fullSubcategory_obj_zero (essentialImageProperty F) _).1 (p.app (op ⦋0⦌) k).property

end

set_option backward.isDefEq.respectTransparency false in
private theorem stable_preimage_of_preservesSmallColimits
    {B C : SSet.{v}} {F : B ⟶ C} (hF : PreservesSmallColimits.{s} F)
    {P : ObjectProperty C.HomotopyCategory} (hP : IsStableUnderSmallColimits.{s} P) :
    IsStableUnderSmallColimits.{s} (fun y ↦ P ((SSet.mapHomotopyCategory F).obj y)) := by
  intro K hK p c hd hc
  apply factor_cone_of_mem_apex p c hd
  let Q : ObjectProperty B.HomotopyCategory := fun y ↦ P ((SSet.mapHomotopyCategory F).obj y)
  let d := (p ≫ (fullSubcategory B Q).ι) ≫ F
  let p' := Subcomplex.lift d (range_le_fullSubcategory_of_vertices P d fun k ↦
    (mem_fullSubcategory_obj_zero Q _).1 (p.app (op ⦋0⦌) k).property)
  have hd' : simplicialRightConeDiagram.app K ≫ (c ≫ F) = p' ≫ (fullSubcategory C P).ι := by
    rw [← Category.assoc, hd, Subcomplex.lift_ι]
  have ha := hP.mem_apex (K := K) p' (c ≫ F) hd' (hF c hc)
  rw [← colimitConeApex_eq_app, colimitConeApex_postcomp] at ha
  exact ha

set_option backward.isDefEq.respectTransparency false in
private theorem generates_of_presheafFunctor_essSurj (A : SSet.{u})
    {C : SSet.{max (u+1) w}} [C.Quasicategory] (F : PresheafAmbient.presheaves.{u,w} A ⟶ C)
    (hF : PreservesSmallColimits.{u} F) (h : SimplicialMap.IsEssentiallySurjective F) :
    MapGeneratesUnderSmallColimits.{u} (PresheafAmbient.yoneda.{u,w} A ≫ F) := by
  intro P hGen hP
  let B := PresheafAmbient.presheaves.{u,w} A
  let Q : ObjectProperty B.HomotopyCategory := fun y ↦ P ((SSet.mapHomotopyCategory F).obj y)
  have hQ : fullSubcategory B Q = ⊤ :=
    PresheafAmbient.yoneda_generatesUnderSmallColimits A Q
      (fun y hy ↦ by
        obtain ⟨x, hx⟩ := hy
        subst y
        exact hGen _ ⟨x, rfl⟩)
      (stable_preimage_of_preservesSmallColimits hF hP)
  have hVert (x : B _⦋0⦌) : Q (HomotopyCategory.mk x) := by
    apply (mem_fullSubcategory_obj_zero Q x).1
    rw [hQ]
    trivial
  change (SSet.mapHomotopyCategory F).EssSurj at h
  apply top_le_iff.mp
  intro d z _
  apply (mem_fullSubcategory_obj P z).2
  intro a
  let y := C.map a.op z
  obtain ⟨Z, ⟨e⟩⟩ := h.mem_essImage (HomotopyCategory.mk y)
  induction Z using SSet.HomotopyCategory.rec with
  | mk x => exact hP.mem_of_iso e (hVert x)

set_option backward.isDefEq.respectTransparency false in
private theorem isFullyFaithful_ambientYoneda (A : SSet.{u}) :
    SimplicialMap.IsFullyFaithful (PresheafAmbient.yoneda.{u,w} A) := by
  let j := PresheafAmbient.yoneda.{u,w} A
  let q := toFullVertexImage j
  let i := (fullVertexImage j).ι
  have hq := ((SimplicialMap.isGeometricEquivalence_iff q).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences q
      (PresheafAmbient.categoricalEquivalences_yonedaCorestriction A))).1
  have hi : SimplicialMap.IsFullyFaithful i := isFullyFaithful_fullSubcategory_ι _
  change SimplicialMap.IsFullyFaithful j
  rw [← toFullVertexImage_ι j]
  apply (SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory (q ≫ i)).2
  intro x y
  exact (isIso_homotopyHomMap_comp_iff q i hq x y).2
    ((SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory i).1 hi
      (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y))

public section

set_option backward.isDefEq.respectTransparency false in
/-- HTT Corollary 5.1.6.11. The original small-colimit-preserving functor
is an equivalence exactly under the three printed conditions on its literal
Yoneda restriction, in any common larger ambient simplicial universe. -/
theorem categoricalEquivalences_presheafFunctor_iff (A : SSet.{u})
    {C : SSet.{max (u+1) w}} [C.Quasicategory] (_hC : AdmitsSmallColimits.{u} C)
    (F : PresheafAmbient.presheaves.{u,w} A ⟶ C) (hF : PreservesSmallColimits.{u} F) :
    SSet.categoricalEquivalences F ↔
      SimplicialMap.IsFullyFaithful (PresheafAmbient.yoneda.{u,w} A ≫ F) ∧
      (∀ a : A _⦋0⦌, IsCompletelyCompact.{u}
        ((PresheafAmbient.yoneda.{u,w} A ≫ F).app (op ⦋0⦌) (ULift.up (ULift.up a)))) ∧
      MapGeneratesUnderSmallColimits.{u} (PresheafAmbient.yoneda.{u,w} A ≫ F) := by
  let j := PresheafAmbient.yoneda.{u,w} A
  constructor
  · intro h
    obtain ⟨hff, hess⟩ := (SimplicialMap.isGeometricEquivalence_iff F).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences F h)
    refine ⟨?_, ?_, generates_of_presheafFunctor_essSurj A F hF hess⟩
    · apply (SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory (j ≫ F)).2
      intro x y
      exact (isIso_homotopyHomMap_comp_iff j F (isFullyFaithful_ambientYoneda A) x y).2
        ((SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory F).1 hff
          (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y))
    · intro a
      exact isCompletelyCompact_image_of_equivalence h (isCompletelyCompact_ambientYonedaVertex a)
  · rintro ⟨hRestrict, hCompact, hGen⟩
    have hff := isFullyFaithful_presheafFunctor A F hF hRestrict hCompact
    apply (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences F).1
    apply (SimplicialMap.isGeometricEquivalence_iff F).2
    refine ⟨hff, ?_⟩
    change (SSet.mapHomotopyCategory F).EssSurj
    constructor
    intro y
    induction y using SSet.HomotopyCategory.rec with
    | mk y =>
      have hEq := hGen (essentialImageProperty F)
        (fun z hz ↦ by
          obtain ⟨a, ha⟩ := hz
          subst z
          exact (SSet.mapHomotopyCategory F).obj_mem_essImage (HomotopyCategory.mk (j.app (op ⦋0⦌) a)))
        (essentialImage_isStableUnderSmallColimits (PresheafAmbient.admitsSmallColimits_presheaves A) hF hff)
      apply (mem_fullSubcategory_obj_zero (essentialImageProperty F) y).1
      change y ∈ (essentialImageSubcategory F).obj _
      rw [show essentialImageSubcategory F = ⊤ from hEq]
      trivial

end
end
end HigherToposTheory
