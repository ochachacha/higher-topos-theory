module

public import HigherToposTheory.Chapter2.InitialSectionEvaluation
public import HigherToposTheory.Chapter3.CartesianCategoricalFibrationsArbitraryBase
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
public import HigherToposTheory.Chapter4.GeneralLeftKanExtension
public import HigherToposTheory.Chapter4.QuillenTheoremA
public import HigherToposTheory.Chapter4.PointwiseKanExtensionTheorem
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
public import HigherToposTheory.Chapter4.RelativeColimitOverCone
public import HigherToposTheory.Chapter5.DetectQuasicategoryAdjunction
public import HigherToposTheory.Chapter5.FilteredFiberLifting
public import HigherToposTheory.Chapter5.FilteredContractible
public import HigherToposTheory.Chapter5.SmallFilteredPosets
public import HigherToposTheory.Chapter5.SmallQuasicategoryReplacement
import HigherToposTheory.Chapter5.SmallQuasicategoryExhaustion
import HigherToposTheory.Chapter2.StrongFinality
import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplices
import LeanFormalizations.Quasicategories.OvercategoryRightFibration
import LeanFormalizations.Quasicategories.PointOvercategoryFinal
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness
import LeanFormalizations.Quasicategories.SimplicialCardinalPresentability
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import Mathlib.Order.TransfiniteIteration

/-!
# Lifting problems for filtered sections

[HTT Lemma 5.4.4.2, April 2017, printed pp. 432–433](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=450).
The base replacement used in this proof needs to preserve strict lifting data.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
  (IsKappaSmall rightFibrations rightFibrations_le_innerFibrations sectionSpace
   sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter)
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

set_option backward.isDefEq.respectTransparency false in

/-- Given a coCartesian fibration over an arbitrary simplicial set, extend its
Cartesian dual along an inner anodyne replacement of the opposite base. Every
lift in the extended fibration of the image of an original monomorphic square
has a strict counterpart in the original fibration. -/
theorem IsCocartesianFibration.exists_based_extension_lifting
    {Y X B : SSet.{u}} {q : Y ⟶ X} (hq : IsCocartesianFibration q)
    {j : X.op ⟶ B} [B.Quasicategory] (hj : innerAnodyneExtensions j) :
    ∃ (Z : SSet.{u}) (p : Z ⟶ B) (_ : IsCartesianFibration p)
      (a : Y.op ⟶ pullback p j) (w : a ≫ pullback.snd p j = opFunctor.map q),
      (∀ x : (Δ[0] : SSet.{u}) ⟶ X.op,
        SimplicialMap.IsCategoricalEquivalence (baseChangeMap w x)) ∧
      ∀ {U V : SSet.{u}} {i : U ⟶ V} [Mono i] {f : U ⟶ Y} {g : V ⟶ X}
        (sq : CommSq f i q g) (l : V.op ⟶ Z),
        opFunctor.map i ≫ l = opFunctor.map f ≫ a ≫ pullback.fst p j →
        l ≫ p = opFunctor.map g ≫ j → sq.HasLift := by
  let hqOp : IsCartesianFibration (opFunctor.map q) := hq
  obtain ⟨Z, p, hp, hpj, a, hFib⟩ := hqOp.exists_extension_of_innerAnodyne hj
  obtain ⟨r, hLeft, _⟩ := MarkedSSet.exists_strongInverse_of_vertexFibers hqOp hpj a hFib
  let w : a.left.hom ≫ pullback.snd p j = opFunctor.map q :=
    congrArg MarkedSSet.Hom.hom (Over.w a)
  refine ⟨Z, p, hp, a.left.hom, w, hFib, ?_⟩
  intro U V i hi f g sq l hli hlp
  let F := SSet.opFunctor.{u}
  let : F.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have sqOp : CommSq (F.map f) (F.map i) (F.map q) (F.map g) := sq.map F
  let l' : V.op ⟶ pullback p j := pullback.lift l (F.map g) hlp
  have hLeft' : F.map i ≫ l' = F.map f ≫ a.left.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, show l' ≫ pullback.fst p j = l from pullback.lift_fst _ _ _,
        Category.assoc]
      exact hli
    · rw [Category.assoc, show l' ≫ pullback.snd p j = F.map g from pullback.lift_snd _ _ _,
        Category.assoc, w]
      exact sqOp.w.symm
  have hRight' : l' ≫ pullback.snd p j = F.map g := pullback.lift_snd _ _ _
  let : Mono (F.map i) := inferInstance
  obtain ⟨k⟩ := (MarkedSSet.hasLift_of_strongLeftInverse hqOp hpj hLeft sqOp
    hLeft' hRight').exists_lift
  refine CommSq.HasLift.mk' ⟨F.preimage k.l, ?_, ?_⟩
  · apply F.map_injective
    rw [F.map_comp, F.map_preimage]
    exact k.fac_left
  · apply F.map_injective
    rw [F.map_comp, F.map_preimage]
    exact k.fac_right

/-- The base used by the based lifting comparison can be chosen `τ`-small
whenever the original base is `τ`-small and `τ` is regular and uncountable. -/
theorem isKappaSmall_smallQuasicategoryReplacement_op {X : SSet.{u}} {τ : Cardinal.{v}}
    (hτ : τ.IsRegular) (hωτ : Cardinal.aleph0 < τ) (hX : IsKappaSmall X τ) :
    IsKappaSmall (smallQuasicategoryReplacement X.op) τ := by
  apply isKappaSmall_smallQuasicategoryReplacement hτ hωτ
  let map (x : X.op.N) : X.N := SSet.N.mk (SSet.opObjEquiv x.simplex)
    ((SSet.opObjEquiv_mem_nonDegenerate_iff X x.simplex).2 x.nonDegenerate)
  refine hX.of_injective map ?_
  intro a b h
  obtain ⟨n, a, rfl⟩ := a.mk_surjective
  obtain ⟨m, b, rfl⟩ := b.mk_surjective
  obtain rfl : n = m := congrArg (fun z : X.N ↦ z.dim) h
  have hab := (SSet.N.ext_iff _ _).1 h
  have hab' := (SSet.S.ext_iff (SSet.opObjEquiv a.val) (SSet.opObjEquiv b.val)).1 hab
  exact congrArg (fun s : X.op.nonDegenerate n ↦ SSet.N.mk s.val s.property)
    (Subtype.ext (SSet.opObjEquiv.injective hab'))

open PointwiseKanExtension

/-- The fiber colimit hypothesis in HTT 5.4.4.2, formulated on the strict fibers. -/
def AdmitsSmallFilteredFiberColimits {Y X : SSet.{u}} (q : Y ⟶ X) (κ τ : Cardinal.{v}) : Prop :=
  ∀ {D : SSet.{u}}, IsKappaSmall D τ → IsKappaFiltered D κ →
    ∀ (s : (Δ[0] : SSet.{u}) ⟶ X) (a : D ⟶ pullback q s),
      ∃ c : simplicialRightCone D ⟶ pullback q s,
        simplicialRightConeDiagram.app D ≫ c = a ∧ IsColimitDiagram c

/-- The transport hypothesis in HTT 5.4.4.2. The transporting map comes from
coCartesian sections of the pullback along the actual base edge. -/
def PreservesSmallFilteredFiberColimits {Y X : SSet.{u}} (q : Y ⟶ X) (κ τ : Cardinal.{v}) : Prop :=
  ∀ e : (Δ[1] : SSet.{u}) ⟶ X,
    ∃ t : RelativeColimitEdgeTransport.Transport q e (𝟙 _),
      ∀ {D : SSet.{u}}, IsKappaSmall D τ → IsKappaFiltered D κ →
        ∀ c : simplicialRightCone D ⟶ RelativeColimitEdgeTransport.endpointFiber q e 1,
          IsColimitDiagram c → IsColimitDiagram (c ≫ t.diagram)

set_option backward.isDefEq.respectTransparency false in
/-- Lift the original source of an interval if its outside comma objects are
small and filtered. Both the prescribed source map and the map from the entire
interval to the base are retained strictly. -/
theorem exists_filtered_interval_lift
    {A B Y X : SSet.{u}} [A.Quasicategory] [B.Quasicategory] [X.Quasicategory]
    (b : A ⟶ B) {q : Y ⟶ X} (hq : IsCocartesianFibration q)
    {κ τ : Cardinal.{v}} (hcolim : AdmitsSmallFilteredFiberColimits q κ τ)
    (htrans : PreservesSmallFilteredFiberColimits q κ τ)
    (G : (cocartesianIntervalCorrespondence b).total ⟶ X)
    (f : A ⟶ Y)
    (w : f ≫ q = (cocartesianIntervalCorrespondence b).sourceInclusion ≫ G)
    (hlinks : ∀ x : OutsideVertex (LeftKanExtension.zeroVertices
        (cocartesianIntervalCorrespondence b).projection),
      let P := LeftKanExtension.zeroVertices (cocartesianIntervalCorrespondence b).projection
      IsKappaSmall (commaLink P x.val) τ ∧ IsKappaFiltered (commaLink P x.val) κ) :
    ∃ F : (cocartesianIntervalCorrespondence b).total ⟶ Y,
      (cocartesianIntervalCorrespondence b).sourceInclusion ≫ F = f ∧ F ≫ q = G := by
  classical
  let M := cocartesianIntervalCorrespondence b
  let P := LeftKanExtension.zeroVertices M.projection
  let s := asIso M.source ≪≫ LeftKanExtension.zeroFiberIsoFullSubcategory M.projection
  have hs : s.hom ≫ (fullSubcategory M.total P).ι = M.sourceInclusion := by
    simp [s, P, IntervalCorrespondence.sourceInclusion]
  have hw : s.inv ≫ f ≫ q = (fullSubcategory M.total P).ι ≫ G := by
    rw [w, ← hs, Category.assoc s.hom, Iso.inv_hom_id_assoc]
  let : M.total.Quasicategory := quasicategory_of_innerFibration M.projection
  have h (x : OutsideVertex P) : ∃ c : simplicialRightCone (commaLink P x.val) ⟶ Y,
      IsRelativeCommaColimit P (s.inv ≫ f) q G c := by
    have hx : IsKappaSmall (commaLink P x.val) τ ∧ IsKappaFiltered (commaLink P x.val) κ :=
      hlinks x
    let a : commaLink P x.val ⟶ Y :=
      linkProjection (fullSubcategory M.total P).ι (SSet.yonedaEquiv.symm x.val) ≫ (s.inv ≫ f)
    have hbase : linkProjection (fullSubcategory M.total P).ι (SSet.yonedaEquiv.symm x.val) ≫
        (s.inv ≫ f) ≫ q =
        simplicialJoinInl (commaLink P x.val) (Δ[0] : SSet.{u}) ≫ inducedCommaCone P G x.val := by
      rw [Category.assoc s.inv, hw, inducedCommaCone, linkEvaluation_inl_assoc]
    have hbase' : a ≫ q =
        simplicialJoinInl (commaLink P x.val) (Δ[0] : SSet.{u}) ≫ inducedCommaCone P G x.val :=
      (Category.assoc _ _ _).trans hbase
    obtain ⟨c, hpref, hbase, hc⟩ := exists_relativeColimitDiagram_over_cone hq
      (hcolim hx.1 hx.2) (fun e ↦ by
        obtain ⟨t, ht⟩ := htrans e
        exact ⟨t, ht hx.1 hx.2⟩) a _ hbase'
    exact ⟨c, ⟨hpref, hbase, (isRelativeColimitDiagram_iff_rlp q c).2
      ((HigherToposTheory.isRelativeColimitDiagram_iff_shared q c).1 hc)⟩⟩
  choose c hc using h
  obtain ⟨F, hF, hFq, _⟩ := exists_strictExtension_of_outsideRelativeCommaColimits
    P (s.inv ≫ f) q G (IsCocartesianFibration.categoricalFibrations hq)
    ((Category.assoc _ _ _).trans hw) c hc
  refine ⟨F, ?_, hFq⟩
  rw [← hs, Category.assoc, hF, Iso.hom_inv_id_assoc]

/-- The image of a link under a map of its source diagrams over the same base. -/
noncomputable def filteredSectionsLinkMap {A B X : SSet.{u}} {a : A ⟶ X} {b : B ⟶ X}
    {k : A ⟶ B} (w : k ≫ b = a) (x : (Δ[0] : SSet.{u}) ⟶ X) :
    relativeLink a x ⟶ relativeLink b x :=
  pullback.lift (pullback.fst _ _) (linkProjection a x ≫ k) (by
    rw [Category.assoc, w, pullback.condition])

/-- A single successor step in the enlargement of a source diagram.
Every specified `τ`-small family of cones on `τ`-small diagrams in its actual
comma objects extends in a common `τ`-small subcomplex of the original total
space. The lifts preserve the original comma data and each prescribed base
cone. The base is an arbitrary simplicial set. -/
theorem exists_small_subcomplex_with_relativeLink_cones
    {Y X : SSet.{u}} {q : Y ⟶ X} (hq : IsCocartesianFibration q)
    {τ : Cardinal.{v}} (hτ : τ.IsRegular)
    (hfib : ∀ x : X _⦋0⦌, IsKappaFiltered (pullback q (SSet.const x : Δ[0] ⟶ X)) τ)
    (A : Y.Subcomplex) (hA : IsKappaSmall A.toSSet τ)
    {J : Type*} (hJ : HasCardinalLT J τ) (D : J → SSet.{u})
    (hD : ∀ j, IsKappaSmall (D j) τ)
    (x : J → ((Δ[0] : SSet.{u}) ⟶ X))
    (d : ∀ j, D j ⟶ relativeLink (A.ι ≫ q) (x j))
    (c : ∀ j, simplicialRightCone (D j) ⟶ simplicialOvercategory (x j))
    (hc : ∀ j, simplicialRightConeDiagram.app (D j) ≫ c j = d j ≫ pullback.fst _ _) :
    ∃ (B : Y.Subcomplex) (hAB : A ≤ B), IsKappaSmall B.toSSet τ ∧
      ∀ j, ∃ e : simplicialRightCone (D j) ⟶ relativeLink (B.ι ≫ q) (x j),
        simplicialRightConeDiagram.app (D j) ≫ e =
          d j ≫ filteredSectionsLinkMap
            (k := SSet.Subcomplex.homOfLE hAB) (by simp) (x j) ∧
        e ≫ pullback.fst _ _ = c j := by
  classical
  let : Fact τ.IsRegular := ⟨hτ⟩
  have lifts (j : J) : ∃ g : simplicialRightCone (D j) ⟶ Y,
      simplicialRightConeDiagram.app (D j) ≫ g = d j ≫ linkProjection _ _ ≫ A.ι ∧
      g ≫ q = c j ≫ simplicialOvercategoryProjection (x j) := by
    have sq : CommSq (d j ≫ linkProjection _ _ ≫ A.ι)
        (simplicialRightConeDiagram.app (D j)) q
        (c j ≫ simplicialOvercategoryProjection (x j)) := ⟨by
      rw [← Category.assoc (simplicialRightConeDiagram.app (D j)), hc j]
      simp only [Category.assoc, linkProjection, pullback.condition]⟩
    obtain ⟨l⟩ := ((hasLiftingProperty_simplicialRightCone_of_isKappaFiltered_fibers
      hq hfib (hD j)).sq_hasLift sq).exists_lift
    exact ⟨l.l, l.fac_left, l.fac_right⟩
  choose g hg hbase using lifts
  let R : J → Y.Subcomplex := fun j ↦ SSet.Subcomplex.range (g j)
  let B := A ⊔ ⨆ j, R j
  have hAB : A ≤ B := le_sup_left
  have hRB (j) : R j ≤ B := (le_iSup R j).trans le_sup_right
  have hR (j) : IsKappaSmall (R j).toSSet τ := by
    have hp : IsKappaSmall (Δ[0] : SSet.{u}) τ :=
      hasCardinalLT_of_finite _ _ hτ.aleph0_le
    exact hasCardinalLT_nonDegenerate_of_epi (SSet.Subcomplex.toRange (g j))
      (IsKappaSmall.join hτ.aleph0_le (hD j) hp)
  have hUnion : IsKappaSmall (⨆ j, R j : Y.Subcomplex).toSSet τ :=
    IsKappaSmall.iSup R hJ hR
  let stages : Bool → Y.Subcomplex := fun b ↦ cond b A (⨆ j, R j)
  have hstages : (⨆ b, stages b) = B := by simp [stages, iSup_bool_eq, B]
  have hB : IsKappaSmall B.toSSet τ := by
    rw [← hstages]
    exact IsKappaSmall.iSup stages (hasCardinalLT_of_finite _ _ hτ.aleph0_le)
      (by intro b; cases b; exacts [hUnion, hA])
  refine ⟨B, hAB, hB, fun j ↦ ?_⟩
  let k := SSet.Subcomplex.lift (g j) (hRB j)
  let e : simplicialRightCone (D j) ⟶ relativeLink (B.ι ≫ q) (x j) :=
    pullback.lift (c j) k (by
      rw [← Category.assoc k, show k ≫ B.ι = g j from SSet.Subcomplex.lift_ι _ _, hbase j])
  refine ⟨e, ?_, pullback.lift_fst _ _ _⟩
  apply pullback.hom_ext
  · simp only [e, Category.assoc, pullback.lift_fst, filteredSectionsLinkMap, hc j]
  · apply (cancel_mono B.ι).1
    simp [e, k, Category.assoc, filteredSectionsLinkMap, hg j, linkProjection]

/-- Count the small subcomplexes by their sets of nondegenerate simplices.
The exponent bound is the strict power hypothesis from HTT 5.4.4.2. -/
theorem hasCardinalLT_small_subcomplexes {A : SSet.{u}} {κ τ : Cardinal.{u}}
    [Fact τ.IsRegular] (hκτ : κ < τ) (hsharp : HasSharpCardinalBound κ τ)
    (hA : IsKappaSmall A τ) : HasCardinalLT {C : A.Subcomplex // IsKappaSmall C.toSSet κ} τ := by
  let P (C : A.Subcomplex) : Set A.N := {s | s.subcomplex ≤ C}
  have hP (C : A.Subcomplex) (hC : IsKappaSmall C.toSSet κ) : HasCardinalLT (P C) κ := by
    let f (s : C.toSSet.N) : P C :=
      ⟨SSet.N.mk (C.ι.app _ s.simplex)
        ((SSet.nonDegenerate_iff_of_mono C.ι s.simplex).2 s.nonDegenerate),
        (SSet.Subcomplex.ofSimplex_le_iff _ C).2 s.simplex.property⟩
    apply hC.of_surjective f
    intro s
    obtain ⟨n, y, hy⟩ := s.val.mk_surjective
    have hs := s.property
    change s.val.subcomplex ≤ C at hs
    rw [hy] at hs
    have hyC : y.val ∈ C.obj (op ⦋n⦌) := (SSet.Subcomplex.ofSimplex_le_iff _ C).1 hs
    let yC : C.toSSet _⦋n⦌ := ⟨y.val, hyC⟩
    exact ⟨SSet.N.mk yC ((SSet.nonDegenerate_iff_of_mono C.ι yC).1 y.property),
      Subtype.ext hy.symm⟩
  apply (hsharp.hasCardinalLT_setCardinalLT hκτ hA).of_injective
    (fun C ↦ ⟨P C.val, hP C.val C.property⟩)
  intro C D h
  have he : P C.val = P D.val := congrArg Subtype.val h
  apply Subtype.ext
  apply le_antisymm
  · rw [SSet.Subcomplex.le_iff_contains_nonDegenerate]
    intro n s hs
    exact (SSet.Subcomplex.ofSimplex_le_iff _ _).1
      (he ▸ (show SSet.N.mk s.val s.property ∈ P C.val from
        (SSet.Subcomplex.ofSimplex_le_iff _ _).2 hs) :
        SSet.N.mk s.val s.property ∈ P D.val)
  · rw [SSet.Subcomplex.le_iff_contains_nonDegenerate]
    intro n s hs
    exact (SSet.Subcomplex.ofSimplex_le_iff _ _).1
      (he.symm ▸ (show SSet.N.mk s.val s.property ∈ P D.val from
        (SSet.Subcomplex.ofSimplex_le_iff _ _).2 hs) :
        SSet.N.mk s.val s.property ∈ P C.val)

private theorem hasCardinalLT_degree {K : SSet.{u}} {τ : Cardinal.{u}}
    [Fact τ.IsRegular] (hτ : Cardinal.aleph0 ≤ τ) (hK : IsKappaSmall K τ) (n : ℕ) :
    HasCardinalLT (K _⦋n⦌) τ := by
  let T (s : K.N) := ⦋n⦌ ⟶ ⦋s.dim⦌
  refine (hasCardinalLT_sigma T τ hK (fun _ ↦ hasCardinalLT_of_finite _ _ hτ)).of_surjective
    (fun z ↦ K.map z.2.op z.1.simplex) (fun x ↦ ?_)
  obtain ⟨m, f, _, y, hy⟩ := K.exists_nonDegenerate x
  exact ⟨⟨SSet.N.mk y.val y.property, f⟩, hy.symm⟩

/-- The strict comma simplicial set over a vertex is small at any uncountable
regular cardinal at which both input simplicial sets are small. -/
theorem isKappaSmall_relativeLink_vertex {K X : SSet.{u}} {τ : Cardinal.{u}}
    [Fact τ.IsRegular] (hτ : Cardinal.aleph0 < τ)
    (hK : IsKappaSmall K τ) (hX : IsKappaSmall X τ)
    (f : K ⟶ X) (x : (Δ[0] : SSet.{u}) ⟶ X) :
    IsKappaSmall (relativeLink f x) τ := by
  have hdeg (n : ℕ) : HasCardinalLT ((relativeLink f x) _⦋n⦌) τ := by
    let encode : ((simplicialOvercategory x) _⦋n⦌) → X _⦋n + 1⦌ := fun z ↦
      SSet.yonedaEquiv ((simplicialJoinStdIso n 0).inv ≫
        (simplicialOvercategoryHomEquiv x _ (SSet.yonedaEquiv.symm z)).val)
    have hencode : Function.Injective encode := by
      intro a b h
      apply SSet.yonedaEquiv.symm.injective
      apply (simplicialOvercategoryHomEquiv x _).injective
      apply Subtype.ext
      exact (cancel_epi (simplicialJoinStdIso n 0).inv).1 (SSet.yonedaEquiv.injective h)
    have hover := (hasCardinalLT_degree hτ.le hX (n + 1)).of_injective encode hencode
    let ev := (CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋n⦌)
    have pb := (IsPullback.of_hasPullback (simplicialOvercategoryProjection x) f).map ev
    refine (hasCardinalLT_prod hτ.le hover (hasCardinalLT_degree hτ.le hK n)).of_injective
      (fun z ↦ ((pullback.fst (simplicialOvercategoryProjection x) f).app _ z,
        (pullback.snd (simplicialOvercategoryProjection x) f).app _ z)) ?_
    intro a b h
    exact Types.ext_of_isPullback pb (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hNat : HasCardinalLT ℕ τ := by simpa [HasCardinalLT] using hτ
  refine (hasCardinalLT_sigma _ τ hNat hdeg).of_injective
    (fun z : (relativeLink f x).N ↦ ⟨z.dim, z.simplex⟩) ?_
  intro a b h
  obtain ⟨n, a, rfl⟩ := a.mk_surjective
  obtain ⟨m, b, rfl⟩ := b.mk_surjective
  obtain rfl : n = m := congrArg Sigma.fst h
  exact congrArg (fun z : (relativeLink f x).nonDegenerate n ↦ SSet.N.mk z.val z.property)
    (Subtype.ext (eq_of_heq (Sigma.mk.inj h).2))

/-- A successor step that covers every `κ`-small diagram in every strict comma
object of the current stage. It uses the literal power bound to count small
subcomplexes and preserves the diagrams over the original quasicategory base. -/
theorem exists_small_subcomplex_with_all_relativeLink_cones
    {Y X : SSet.{u}} [X.Quasicategory] {q : Y ⟶ X} (hq : IsCocartesianFibration q)
    {κ τ : Cardinal.{u}} (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hκτ : κ < τ)
    (hsharp : HasSharpCardinalBound κ τ)
    (hfib : ∀ x : X _⦋0⦌, IsKappaFiltered (pullback q (SSet.const x : Δ[0] ⟶ X)) τ)
    (hX : IsKappaSmall X τ) (A : Y.Subcomplex) (hA : IsKappaSmall A.toSSet τ) :
    ∃ (B : Y.Subcomplex) (hAB : A ≤ B), IsKappaSmall B.toSSet τ ∧
      ∀ (x : X _⦋0⦌) {D : SSet.{u}} (_ : IsKappaSmall D κ)
        (d : D ⟶ relativeLink (A.ι ≫ q) (SSet.const x : Δ[0] ⟶ X)),
        ∃ e : simplicialRightCone D ⟶ relativeLink (B.ι ≫ q) (SSet.const x : Δ[0] ⟶ X),
          simplicialRightConeDiagram.app D ≫ e =
            d ≫ filteredSectionsLinkMap (k := SSet.Subcomplex.homOfLE hAB) (by simp)
              (SSet.const x) := by
  classical
  let : Fact τ.IsRegular := ⟨hτ⟩
  let v (x : X _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
  let L (x : X _⦋0⦌) := relativeLink (A.ι ≫ q) (v x)
  let T (x : X _⦋0⦌) := {C : (L x).Subcomplex // IsKappaSmall C.toSSet κ}
  let J := Σ x, T x
  let D (j : J) : SSet.{u} := j.2.val.toSSet
  have hJ : HasCardinalLT J τ :=
    hasCardinalLT_sigma T τ hX.vertices fun x ↦
      hasCardinalLT_small_subcomplexes hκτ hsharp
        (isKappaSmall_relativeLink_vertex (hκ.aleph0_le.trans_lt hκτ) hA hX _ (v x))
  let d (j : J) : D j ⟶ L j.1 := j.2.val.ι
  have cones (j : J) : ∃ c : simplicialRightCone (D j) ⟶ simplicialOvercategory (v j.1),
      simplicialRightConeDiagram.app (D j) ≫ c = d j ≫ pullback.fst _ _ := by
    let e := simplicialOvercategoryIsoShared (v j.1)
    let : (LeanFormalizations.Quasicategories.leftJoinExtensions (v j.1)).Quasicategory :=
      LeanFormalizations.Quasicategories.quasicategory_leftJoinExtensions (v j.1)
    have h := (isKappaFiltered_iff_of_iso e τ).2
      (isKappaFiltered_of_isFinal hτ _ (LeanFormalizations.Quasicategories.isFinal_pointOvercategoryIdentity j.1))
    exact h.2.2 (j.2.property.of_le hκτ.le) _
  choose c hc using cones
  obtain ⟨B, hAB, hB, hLift⟩ := exists_small_subcomplex_with_relativeLink_cones
    hq hτ hfib A hA hJ D (fun j ↦ j.2.property.of_le hκτ.le) (fun j ↦ v j.1) d c hc
  refine ⟨B, hAB, hB, fun x K hK a ↦ ?_⟩
  let C := SSet.Subcomplex.range a
  let j : J := ⟨x, C, hasCardinalLT_nonDegenerate_of_epi (SSet.Subcomplex.toRange a) hK⟩
  obtain ⟨e, he, _⟩ := hLift j
  refine ⟨simplicialRightConeFunctor.map (SSet.Subcomplex.toRange a) ≫ e, ?_⟩
  have hn := (simplicialRightConeDiagram.naturality (SSet.Subcomplex.toRange a)).symm
  rw [← Category.assoc, hn, Category.assoc, he]
  change SSet.Subcomplex.toRange a ≫ (SSet.Subcomplex.range a).ι ≫ _ = _
  rw [← Category.assoc, SSet.Subcomplex.toRange_ι]

set_option backward.isDefEq.respectTransparency false in
/-- Enlarge a small subcomplex of the total quasicategory so that all of its
strict comma objects over the original base are small and `κ`-filtered. -/
theorem exists_small_subcomplex_with_filtered_relativeLinks
    {Y X : SSet.{u}} [X.Quasicategory] {q : Y ⟶ X} (hq : IsCocartesianFibration q)
    {κ τ : Cardinal.{u}} (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hκτ : κ < τ)
    (hsharp : HasSharpCardinalBound κ τ)
    (hfib : ∀ x : X _⦋0⦌, IsKappaFiltered (pullback q (SSet.const x : Δ[0] ⟶ X)) τ)
    (hX : IsKappaSmall X τ) (A : Y.Subcomplex) (hA : IsKappaSmall A.toSSet τ) :
    ∃ B : Y.Subcomplex, A ≤ B ∧ IsKappaSmall B.toSSet τ ∧ B.toSSet.Quasicategory ∧
      ∀ x : X _⦋0⦌, IsKappaSmall (relativeLink (B.ι ≫ q) (SSet.const x : Δ[0] ⟶ X)) τ ∧
        IsKappaFiltered (relativeLink (B.ι ≫ q) (SSet.const x : Δ[0] ⟶ X)) κ := by
  classical
  let : Fact κ.IsRegular := ⟨hκ⟩
  let : Fact τ.IsRegular := ⟨hτ⟩
  let : InnerFibration q := (innerFibration_iff q).2 ((isCocartesianFibration_iff_shared q).1 hq).1
  let : Y.Quasicategory := quasicategory_of_innerFibration q
  have hωτ := hκ.aleph0_le.trans_lt hκτ
  have enlarge (C : Y.Subcomplex) (hC : IsKappaSmall C.toSSet τ) :
      ∃ (E : Y.Subcomplex) (hCE : C ≤ E),
        IsKappaSmall E.toSSet τ ∧ E.toSSet.Quasicategory ∧
        ∀ (x : X _⦋0⦌) {D : SSet.{u}} (_ : IsKappaSmall D κ)
          (d : D ⟶ relativeLink (C.ι ≫ q) (SSet.const x : Δ[0] ⟶ X)),
          ∃ e : simplicialRightCone D ⟶ relativeLink (E.ι ≫ q) (SSet.const x : Δ[0] ⟶ X),
            simplicialRightConeDiagram.app D ≫ e =
              d ≫ filteredSectionsLinkMap (k := SSet.Subcomplex.homOfLE hCE) (by simp)
                (SSet.const x) := by
    obtain ⟨C', hCC', hC', h⟩ :=
      exists_small_subcomplex_with_all_relativeLink_cones hq hκ hτ hκτ hsharp hfib hX C hC
    obtain ⟨E, hC'E, hE, hEq⟩ := exists_isKappaSmall_quasicategory_subcomplex hτ hωτ C' hC'
    refine ⟨E, hCC'.trans hC'E, hE, hEq, fun x D hD d ↦ ?_⟩
    obtain ⟨e, he⟩ := h x hD d
    let m := filteredSectionsLinkMap
      (k := SSet.Subcomplex.homOfLE hC'E) (by simp : _ ≫ (E.ι ≫ q) = C'.ι ≫ q)
      (SSet.const x : Δ[0] ⟶ X)
    refine ⟨e ≫ m, ?_⟩
    rw [← Category.assoc, he]
    apply pullback.hom_ext
    · simp [m, filteredSectionsLinkMap, Category.assoc]
    · apply (cancel_mono E.ι).1
      simp [m, filteredSectionsLinkMap, Category.assoc, linkProjection]
  let J := κ.ord.ToType
  have : Nonempty J := Cardinal.nonempty_ord_toType hκ.ne_zero
  let : OrderBot J := WellFoundedLT.toOrderBot J
  let : NoMaxOrder J := Cardinal.noMaxOrder hκ.aleph0_le
  let next (C : Y.Subcomplex) :=
    if h : IsKappaSmall C.toSSet τ then (enlarge C h).choose else C
  have hnext (C) : C ≤ next C := by
    by_cases h : IsKappaSmall C.toSSet τ
    · simpa only [next, dite_eq_left h] using (enlarge C h).choose_spec.choose
    · simp [next, h]
  let stage (j : J) := supTransfiniteIterate next j A
  have hmono : Monotone stage := supTransfiniteIterate_monotone _ hnext
  have hJ : HasCardinalLT J τ := by simpa [J, hasCardinalLT_iff_cardinal_mk_lt] using hκτ
  have hsmall (j : J) : IsKappaSmall (stage j).toSSet τ := by
    induction j using SuccOrder.limitRecOn with
    | isMin j hj => simpa [stage, hj.eq_bot] using hA
    | succ j hj ih =>
      simpa only [stage, supTransfiniteIterate_succ_of_not_isMax _ _ hj, next, dite_eq_left ih] using
        (enlarge (stage j) ih).choose_spec.choose_spec.1
    | isSuccLimit j hj ih =>
      rw [show stage j = ⨆ k : Set.Iio j, stage k from supTransfiniteIterate_limit _ _ hj]
      exact IsKappaSmall.iSup _ (hJ.of_injective Subtype.val Subtype.val_injective)
        (fun k ↦ ih k k.property)
  let B : Y.Subcomplex := ⨆ j, stage j
  have hB := IsKappaSmall.iSup stage hJ hsmall
  have hst (j : J) : stage (Order.succ j) = (enlarge (stage j) (hsmall j)).choose := by
    refine (supTransfiniteIterate_succ next A j).trans ?_
    exact dite_eq_left (hsmall j)
  have hsuccq (j : J) : (stage (Order.succ j)).toSSet.Quasicategory :=
    (hst j).symm ▸ (enlarge (stage j) (hsmall j)).choose_spec.choose_spec.2.1
  let F := hmono.functor
  let c := Preorder.colimitCoconeOfIsLUB F (isLUB_iSup (f := stage))
  have hcolim := isColimitOfPreserves SSet.Subcomplex.toSSetFunctor c.isColimit
  have hBq : B.toSSet.Quasicategory := by
    constructor
    intro n i f hi₀ hiₙ
    let : Fact Cardinal.aleph0.{u}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
    let : IsCardinalFiltered J Cardinal.aleph0.{u} :=
      IsCardinalFiltered.of_le J hκ.aleph0_le
    obtain ⟨j, g, hg⟩ := LeanFormalizations.Quasicategories.exists_factor_of_isKappaSmall hcolim
      (hasCardinalLT_of_finite _ _ le_rfl) f
    let : (stage (Order.succ j)).toSSet.Quasicategory := hsuccq j
    let t := SSet.Subcomplex.homOfLE (hmono (Order.le_succ j))
    obtain ⟨l, hl⟩ := SSet.Quasicategory.hornFilling hi₀ hiₙ (g ≫ t)
    refine ⟨l ≫ SSet.Subcomplex.homOfLE (le_iSup stage (Order.succ j)), ?_⟩
    change g ≫ SSet.Subcomplex.homOfLE (le_iSup stage j) = f at hg
    rw [← hg, ← Category.assoc, ← hl, Category.assoc]
    exact congrArg (g ≫ ·) (SSet.Subcomplex.homOfLE_comp _ _).symm
  refine ⟨B, by simpa [stage] using le_iSup stage (⊥ : J), hB, hBq, fun x ↦ ?_⟩
  let v : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
  refine ⟨isKappaSmall_relativeLink_vertex hωτ hB hX _ v, ?_, hκ, fun K hK d ↦ ?_⟩
  · let : B.toSSet.Quasicategory := hBq
    let r := simplicialOvercategoryProjection v
    let hr : rightFibrations r := (isRightFibration_iff_rightFibrations r).1
      (isRightFibration_simplicialOvercategoryProjection v)
    let : InnerFibration (pullback.snd r (B.ι ≫ q)) :=
      (innerFibration_iff _).2 (rightFibrations_le_innerFibrations _
        (rightFibrations.of_isPullback (IsPullback.of_hasPullback r (B.ι ≫ q)) hr))
    exact quasicategory_of_innerFibration (pullback.snd r (B.ι ≫ q))
  · obtain ⟨j, a, ha⟩ := LeanFormalizations.Quasicategories.exists_factor_of_isKappaSmall hcolim hK
      (d ≫ linkProjection _ v)
    let t : (stage j).toSSet ⟶ B.toSSet := SSet.Subcomplex.homOfLE (le_iSup stage j)
    change a ≫ t = d ≫ linkProjection _ v at ha
    let a' : K ⟶ relativeLink ((stage j).ι ≫ q) v :=
      pullback.lift (d ≫ pullback.fst _ _) a (by
        rw [Category.assoc, pullback.condition, ← Category.assoc, ← ha, Category.assoc]
        change a ≫ t ≫ B.ι ≫ q = a ≫ (stage j).ι ≫ q
        rw [SSet.Subcomplex.homOfLE_ι_assoc])
    let E := (enlarge (stage j) (hsmall j)).choose
    have hEB : E ≤ B := by
      change (enlarge (stage j) (hsmall j)).choose ≤ B
      rw [← hst j]
      exact le_iSup stage (Order.succ j)
    obtain ⟨e, he⟩ := (enlarge (stage j) (hsmall j)).choose_spec.choose_spec.2.2 x hK a'
    let m : relativeLink (E.ι ≫ q) v ⟶ relativeLink (B.ι ≫ q) v :=
      filteredSectionsLinkMap (k := SSet.Subcomplex.homOfLE hEB) (by simp) v
    refine ⟨e ≫ m, ?_⟩
    rw [← Category.assoc, he]
    apply pullback.hom_ext
    · change ((a' ≫ filteredSectionsLinkMap _ v) ≫ m) ≫ pullback.fst _ _ =
        d ≫ pullback.fst _ _
      simp [m, a', filteredSectionsLinkMap, Category.assoc]
    · apply (cancel_mono B.ι).1
      rw [← ha]
      change ((a' ≫ filteredSectionsLinkMap _ v) ≫ m) ≫ pullback.snd _ _ ≫ B.ι =
        ((a : K ⟶ (stage j).toSSet) ≫ t) ≫ B.ι
      simp [m, a', filteredSectionsLinkMap, Category.assoc, linkProjection]
      change (a : K ⟶ (stage j).toSSet) ≫
        SSet.Subcomplex.homOfLE ((enlarge (stage j) (hsmall j)).choose_spec.choose) ≫ E.ι =
          a ≫ t ≫ B.ι
      rw [SSet.Subcomplex.homOfLE_ι, show t ≫ B.ι = (stage j).ι from
        SSet.Subcomplex.homOfLE_ι _]
      rfl

/-- The section part of the argument reduces to a relative cone lift on the
product with the original base. -/
theorem isKappaFiltered_sections_of_product_cone_lifts
    {Y X : SSet.{u}} {q : Y ⟶ X} (hq : IsCocartesianFibration q)
    {τ : Cardinal.{v}} (hτ : τ.IsRegular)
    (h : ∀ {D : SSet.{u}}, IsKappaSmall D τ →
      ∀ (f : X ⊗ D ⟶ Y), f ≫ q = fst X D →
        ∃ F : X ⊗ simplicialRightCone D ⟶ Y,
          (X ◁ simplicialRightConeDiagram.app D) ≫ F = f ∧ F ≫ q = fst _ _) :
    IsKappaFiltered (sectionSpace q (𝟙 X)) τ := by
  let : InnerFibration q := (innerFibration_iff q).2 ((isCocartesianFibration_iff_shared q).1 hq).1
  refine ⟨quasicategory_sectionSpace_of_innerFibration q (𝟙 X), hτ, fun D hD f ↦ ?_⟩
  let f' := sectionSpaceHomEquiv q (𝟙 X) D f
  obtain ⟨F, hF, hqF⟩ := h hD f'.val (f'.property.trans (Category.comp_id _))
  let e := sectionSpaceHomEquiv q (𝟙 X) (simplicialRightCone D)
  let g := e.symm ⟨F, hqF.trans (Category.comp_id _).symm⟩
  refine ⟨g, (sectionSpaceHomEquiv q (𝟙 X) D).injective (Subtype.ext ?_)⟩
  rw [sectionSpaceHomEquiv_comp_parameter]
  change (X ◁ simplicialRightConeDiagram.app D) ≫ (e g).val = f'.val
  rw [show (e g).val = F from congrArg Subtype.val (e.apply_symm_apply _)]
  exact hF

set_option backward.isDefEq.respectTransparency false in
/-- A finite cone-lifting criterion for cofinality of the original evaluator.
The extension must retain both the original section family and its cone
from the prescribed strict-fiber vertex. -/
theorem isCofinal_strictFiberSectionEvaluation_of_cone_lifts
    {Y X : SSet.{u}} {q : Y ⟶ X} (hq : IsCocartesianFibration q) (x : X _⦋0⦌)
    (h : let P := (Δ[0] : SSet.{u})
         let C := sectionSpace q (𝟙 X)
         let E := pullback q (SSet.const x : P ⟶ X)
         let ev := strictFiberSectionEvaluation q x
         ∀ (y : E _⦋0⦌) {D : SSet.{u}}, D.Finite → ∀ (f : D ⟶ C)
           (a : simplicialJoin P D ⟶ E),
           simplicialJoinInl P D ≫ a = SSet.const y →
           simplicialJoinInr P D ≫ a = f ≫ ev →
           ∃ (F : simplicialRightCone D ⟶ C) (b : simplicialJoin P (simplicialRightCone D) ⟶ E),
             simplicialRightConeDiagram.app D ≫ F = f ∧
             simplicialJoinBifunctor.map (𝟙 P ×ₘ simplicialRightConeDiagram.app D) ≫ b = a ∧
             simplicialJoinInl P _ ≫ b = SSet.const y ∧ simplicialJoinInr P _ ≫ b = F ≫ ev) :
    IsCofinal (strictFiberSectionEvaluation q x) := by
  let P := (Δ[0] : SSet.{u})
  let E := pullback q (SSet.const x : P ⟶ X)
  let ev := strictFiberSectionEvaluation q x
  let : InnerFibration q := (innerFibration_iff q).2 ((isCocartesianFibration_iff_shared q).1 hq).1
  let : E.Quasicategory := quasicategory_of_innerFibration (pullback.snd q (SSet.const x : P ⟶ X))
  apply (isCofinal_iff_isWeaklyContractible_pullback ev).2
  intro y
  let v : P ⟶ E := SSet.const y
  apply isWeaklyContractible_of_extend_simplicialRightCone
  intro D hD t
  let f := t ≫ pullback.fst ev (simplicialUndercategoryProjection v)
  let u := t ≫ pullback.snd ev (simplicialUndercategoryProjection v)
  let a := simplicialUndercategoryHomEquiv v D u
  have hproj : u ≫ simplicialUndercategoryProjection v = f ≫ ev := by
    simp only [u, f, Category.assoc, pullback.condition]
  obtain ⟨F, b, hF, hb, hleft, hright⟩ := h y hD f a.val a.property
    ((simplicialUndercategoryProjection_homEquiv v u).symm.trans hproj)
  let b' := (simplicialUndercategoryHomEquiv v (simplicialRightCone D)).symm ⟨b, hleft⟩
  have he : F ≫ ev = b' ≫ simplicialUndercategoryProjection v := by
    rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    exact hright.symm
  refine ⟨pullback.lift F b' he, ?_⟩
  apply pullback.hom_ext
  · simpa only [Category.assoc, pullback.lift_fst] using hF
  · rw [Category.assoc, pullback.lift_snd]
    apply (simplicialUndercategoryHomEquiv v D).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
    exact hb

end HigherToposTheory
