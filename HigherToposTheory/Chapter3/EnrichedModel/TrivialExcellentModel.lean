module

public import HigherToposTheory.Chapter1.TrivialModelStructure
public import HigherToposTheory.Chapter3.EnrichedModel.DerivedInversion
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import Mathlib.CategoryTheory.Presentable.StrongGenerator

/-!
# The excellent trivial model

[HTT Example A.3.2.19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=881).
The original generating cofibrations for the trivial model can be taken as
initial-object maps and folds for a small strong generator. An invertible
localized edge already has a strict inverse in the original enrichment.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty MonoidalCategory
open Functor.LaxMonoidal

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w u

section Generators

variable {V : Type u} [Category.{w} V] [HasInitial V] [HasBinaryCoproducts V]

private def generatorArrow (P : ObjectProperty V) [ObjectProperty.Small.{w} P]
    (k : Bool × Shrink.{w} { G : V // P G }) : Arrow V :=
  let G := (equivShrink { G : V // P G }).symm k.2 |>.val
  if k.1 then Arrow.mk (coprod.desc (𝟙 G) (𝟙 G)) else Arrow.mk (initial.to G)

private theorem generatorArrow_rlp (P : ObjectProperty V) [ObjectProperty.Small.{w} P]
    (hP : P.IsStrongGenerator) : (ofHoms (fun k ↦ (generatorArrow P k).hom)).rlp = isomorphisms V := by
  ext X Y f
  constructor
  · intro hf
    have hSurj (G : V) (hG : P G) : Function.Surjective (fun g : G ⟶ X ↦ g ≫ f) := by
      intro g
      let k := (false, equivShrink { G : V // P G } ⟨G, hG⟩)
      have hi : ofHoms (fun k ↦ (generatorArrow P k).hom) (initial.to G) := by
        apply (ofHoms_iff _ _).2
        refine ⟨k, ?_⟩
        rw [Arrow.mk_eq]
        change Arrow.mk (initial.to G) = Arrow.mk (initial.to
          ((equivShrink { G : V // P G }).symm ((equivShrink { G : V // P G }) ⟨G, hG⟩)).val)
        exact congrArg (fun x : { G : V // P G } ↦ Arrow.mk (initial.to x.val))
          ((equivShrink { G : V // P G }).symm_apply_apply ⟨G, hG⟩).symm
      let : HasLiftingProperty (initial.to G) f := hf _ hi
      let sq : CommSq (initial.to X) (initial.to G) f g := ⟨initialIsInitial.hom_ext _ _⟩
      exact ⟨sq.lift, sq.fac_right⟩
    have hInj (G : V) (hG : P G) (g h : G ⟶ X) (he : g ≫ f = h ≫ f) : g = h := by
      let k := (true, equivShrink { G : V // P G } ⟨G, hG⟩)
      let fold : G ⨿ G ⟶ G := coprod.desc (𝟙 G) (𝟙 G)
      have hi : ofHoms (fun k ↦ (generatorArrow P k).hom) fold := by
        apply (ofHoms_iff _ _).2
        refine ⟨k, ?_⟩
        rw [Arrow.mk_eq]
        change Arrow.mk fold = Arrow.mk (coprod.desc (𝟙 _) (𝟙 _))
        exact congrArg (fun x : { G : V // P G } ↦ Arrow.mk (coprod.desc (𝟙 x.val) (𝟙 x.val)))
          ((equivShrink { G : V // P G }).symm_apply_apply ⟨G, hG⟩).symm
      let : HasLiftingProperty fold f := hf _ hi
      let sq : CommSq (coprod.desc g h) fold f (g ≫ f) := ⟨by ext <;> simp [fold, he]⟩
      have h₁ : sq.lift = g := by
        have hh := congrArg (fun z ↦ coprod.inl ≫ z) sq.fac_left
        rw [← Category.assoc, show coprod.inl ≫ fold = 𝟙 G from coprod.inl_desc _ _,
          Category.id_comp, coprod.inl_desc] at hh
        exact hh
      have h₂ : sq.lift = h := by
        have hh := congrArg (fun z ↦ coprod.inr ≫ z) sq.fac_left
        rw [← Category.assoc, show coprod.inr ≫ fold = 𝟙 G from coprod.inr_desc _ _,
          Category.id_comp, coprod.inr_desc] at hh
        exact hh
      exact h₁.symm.trans h₂
    let : Mono f := ⟨fun g h he ↦ hP.isSeparating g h (fun G hG i ↦
      hInj G hG (i ≫ g) (i ≫ h) (by simp only [Category.assoc, he]))⟩
    exact hP.isIso_of_mono f hSurj
  · intro hf
    let : IsIso f := hf
    intro A B g hg
    infer_instance

end Generators

section Base

variable (V : Type u) [Category.{w} V] [IsLocallyPresentable.{w} V]

local instance : HasLimitsOfSize.{w,w} V := hasLimitsOfSize_of_isLocallyPresentable
local instance : ModelCategory V := HigherToposTheory.trivialModelStructure V

/-- The trivial model is cofibrantly generated. The small family on a strong
generator consists of the initial maps and fold maps. The second family is empty. -/
theorem trivialModelCofibrationGenerators :
    ∃ (I : Type w) (A B : I → V) (i : ∀ k, A k ⟶ B k),
      (ofHoms i).rlp = trivialFibrations V ∧ weakSaturation.{w} (ofHoms i) = cofibrations V ∧
        (⊥ : MorphismProperty V).rlp = fibrations V := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} V
  obtain ⟨P, _, hP, _⟩ := (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator V κ).1 inferInstance
  let a := generatorArrow P
  let i := fun k ↦ (a k).hom
  let : IsSmall.{w} (ofHoms i) := isSmall_ofHoms _
  have hI : (ofHoms i).rlp = trivialFibrations V := by
    rw [generatorArrow_rlp P hP]
    change isomorphisms V = ⊤ ⊓ isomorphisms V
    rw [top_inf_eq]
  refine ⟨_, fun k ↦ (a k).left, fun k ↦ (a k).right, i, hI, ?_, ?_⟩
  · rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable, hI, trivialFibrations_llp]
  · ext X Y f
    constructor
    · intro _
      trivial
    · intro _ A B g h
      exact h.elim

end Base

section StrictInversion

attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]

private abbrev Walk := WalkingIsomorphismObject.{w} V

private def walkingUnitArrow (a b : Walk (V := V)) :
    ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b := ForgetEnrichment.homOf V (𝟙 _)

private def walkingUnitIso :
    ForgetEnrichment.of V (WalkingIsomorphismObject.source : Walk (V := V)) ≅
      ForgetEnrichment.of V (WalkingIsomorphismObject.target : Walk (V := V)) where
  hom := walkingUnitArrow _ _
  inv := walkingUnitArrow _ _
  hom_inv_id := by
    unfold walkingUnitArrow
    rw [← ForgetEnrichment.homOf_comp]
    let x : Walk (V := V) := WalkingIsomorphismObject.source
    change ForgetEnrichment.homOf V (X := x) (Y := x)
      ((λ_ (𝟙_ V)).inv ≫ (𝟙 _ ⊗ₘ 𝟙 _) ≫ (λ_ (𝟙_ V)).hom) = _
    simp only [MonoidalCategory.id_tensorHom_id, Category.id_comp, Iso.inv_hom_id]
    exact ForgetEnrichment.homOf_eId V x
  inv_hom_id := by
    unfold walkingUnitArrow
    rw [← ForgetEnrichment.homOf_comp]
    let x : Walk (V := V) := WalkingIsomorphismObject.target
    change ForgetEnrichment.homOf V (X := x) (Y := x)
      ((λ_ (𝟙_ V)).inv ≫ (𝟙 _ ⊗ₘ 𝟙 _) ≫ (λ_ (𝟙_ V)).hom) = _
    simp only [MonoidalCategory.id_tensorHom_id, Category.id_comp, Iso.inv_hom_id]
    exact ForgetEnrichment.homOf_eId V x

variable {C : EnrichedCat.{w,u,w} V}

private abbrev isoTarget {a b : C} (_ : ForgetEnrichment.of V a ≅ ForgetEnrichment.of V b) :
    Walk (V := V) → C
  | .source => a
  | .target => b

private def isoArrow {a b : C} (e : ForgetEnrichment.of V a ≅ ForgetEnrichment.of V b) :
    (x y : Walk (V := V)) → ForgetEnrichment.of V (isoTarget e x) ⟶
      ForgetEnrichment.of V (isoTarget e y)
  | .source, .source => 𝟙 _
  | .source, .target => e.hom
  | .target, .source => e.inv
  | .target, .target => 𝟙 _

private theorem isoArrow_comp {a b : C} (e : ForgetEnrichment.of V a ≅ ForgetEnrichment.of V b)
    (x y z : Walk (V := V)) : isoArrow e x y ≫ isoArrow e y z = isoArrow e x z := by
  cases x <;> cases y <;> cases z <;> simp [isoArrow]

private def strictIsoClassifier {a b : C}
    (e : ForgetEnrichment.of V a ≅ ForgetEnrichment.of V b) : walkingIsomorphism V ⟶ C where
  obj := isoTarget e
  map x y := ForgetEnrichment.homTo V (isoArrow e x y)
  map_id x := by
    cases x
    · change 𝟙 _ ≫ ForgetEnrichment.homTo V (𝟙 (ForgetEnrichment.of V a)) = eId V a
      exact (Category.id_comp _).trans (ForgetEnrichment.homTo_id V (ForgetEnrichment.of V a))
    · change 𝟙 _ ≫ ForgetEnrichment.homTo V (𝟙 (ForgetEnrichment.of V b)) = eId V b
      exact (Category.id_comp _).trans (ForgetEnrichment.homTo_id V (ForgetEnrichment.of V b))
  map_comp x y z := by
    change (λ_ (𝟙_ V)).hom ≫ ForgetEnrichment.homTo V (isoArrow e x z) =
      (ForgetEnrichment.homTo V (isoArrow e x y) ⊗ₘ ForgetEnrichment.homTo V (isoArrow e y z)) ≫
        eComp V _ _ _
    apply (cancel_epi (λ_ (𝟙_ V)).inv).1
    rw [Iso.inv_hom_id_assoc, ← Category.assoc, ← ForgetEnrichment.homTo_comp]
    exact congrArg (ForgetEnrichment.homTo V) (isoArrow_comp e x y z).symm

variable [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

/-- The edge classified by the original enriched walking arrow before base localization. -/
def strictClassifiedEdge (f : walkingArrow (𝟙_ V) ⟶ C) :
    ForgetEnrichment.of V (f.obj WalkingArrow.Obj.source) ⟶
      ForgetEnrichment.of V (f.obj WalkingArrow.Obj.target) :=
  ForgetEnrichment.homOf V (f.map WalkingArrow.Obj.source WalkingArrow.Obj.target)

/-- The enriched classifier of the actual strict inverse. -/
def extendStrictIsomorphism (f : walkingArrow (𝟙_ V) ⟶ C) [IsIso (strictClassifiedEdge f)] :
    walkingIsomorphism V ⟶ C := strictIsoClassifier (asIso (strictClassifiedEdge f))

/-- The strict classifier restricts to the supplied forward arrow. -/
@[reassoc]
theorem walkingArrowToIsomorphism_extendStrictIsomorphism
    (f : walkingArrow (𝟙_ V) ⟶ C) [IsIso (strictClassifiedEdge f)] :
    walkingArrowToIsomorphism V ≫ extendStrictIsomorphism f = f := by
  refine WalkingArrow.ext (𝟙_ V) (F := walkingArrowToIsomorphism V ≫ extendStrictIsomorphism f)
    (G := f) (by rfl) (by rfl) ?_
  change (𝟙 _ ≫ ForgetEnrichment.homTo V (strictClassifiedEdge f)) ≫ eqToHom _ = _
  change (𝟙 _ ≫ ForgetEnrichment.homTo V (strictClassifiedEdge f)) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]
  exact ForgetEnrichment.homTo_homOf V (f.map WalkingArrow.Obj.source WalkingArrow.Obj.target)

private theorem strictClassifiedEdge_walkingArrowToIsomorphism_comp
    (g : walkingIsomorphism V ⟶ C) :
    strictClassifiedEdge (walkingArrowToIsomorphism V ≫ g) = g.forget.map (walkingUnitIso.hom) := by
  change ForgetEnrichment.homOf V (𝟙 _ ≫ g.map WalkingIsomorphismObject.source
    WalkingIsomorphismObject.target) = _
  rfl

omit [HasInitial V] [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
private theorem strictIsoClassifier_mapIso (g : walkingIsomorphism V ⟶ C) :
    strictIsoClassifier (g.forget.mapIso walkingUnitIso) = g := by
  apply EnrichedFunctor.ext V (fun x ↦ by cases x <;> rfl)
  rintro (_ | _) (_ | _)
  · change ForgetEnrichment.homTo V (𝟙 _) ≫ 𝟙 _ = _
    rw [Category.comp_id, ForgetEnrichment.homTo_id]
    exact (g.map_id WalkingIsomorphismObject.source).symm.trans (Category.id_comp _)
  · change (𝟙 _ ≫ g.map WalkingIsomorphismObject.source WalkingIsomorphismObject.target) ≫ 𝟙 _ = _
    simp
  · change (𝟙 _ ≫ g.map WalkingIsomorphismObject.target WalkingIsomorphismObject.source) ≫ 𝟙 _ = _
    simp
  · change ForgetEnrichment.homTo V (𝟙 _) ≫ 𝟙 _ = _
    rw [Category.comp_id, ForgetEnrichment.homTo_id]
    exact (g.map_id WalkingIsomorphismObject.target).symm.trans (Category.id_comp _)

private theorem extendStrictIsomorphism_restrict (g : walkingIsomorphism V ⟶ C)
    [IsIso (strictClassifiedEdge (walkingArrowToIsomorphism V ≫ g))] :
    extendStrictIsomorphism (walkingArrowToIsomorphism V ≫ g) = g := by
  have he : asIso (strictClassifiedEdge (walkingArrowToIsomorphism V ≫ g)) = g.forget.mapIso walkingUnitIso :=
    Iso.ext (strictClassifiedEdge_walkingArrowToIsomorphism_comp g)
  unfold extendStrictIsomorphism
  rw [he]
  exact strictIsoClassifier_mapIso g

/-- Equality of extensions of a strict isomorphism is determined by the
original forward arrow. -/
theorem epi_walkingArrowToIsomorphism : Epi (walkingArrowToIsomorphism V) := by
  constructor
  intro D g h hh
  let i := walkingArrowToIsomorphism V
  have ig : IsIso (strictClassifiedEdge (i ≫ g)) := by
    unfold i
    rw [strictClassifiedEdge_walkingArrowToIsomorphism_comp]
    exact (g.forget.mapIso walkingUnitIso).isIso_hom
  have ih : IsIso (strictClassifiedEdge (i ≫ h)) := by
    unfold i
    rw [strictClassifiedEdge_walkingArrowToIsomorphism_comp]
    exact (h.forget.mapIso walkingUnitIso).isIso_hom
  let extend (f : {f : walkingArrow (𝟙_ V) ⟶ D // IsIso (strictClassifiedEdge f)}) :=
    letI := f.2
    extendStrictIsomorphism f.1
  have hc : extend ⟨i ≫ g, ig⟩ = extend ⟨i ≫ h, ih⟩ := congrArg extend (Subtype.ext hh)
  exact (extendStrictIsomorphism_restrict g).symm.trans (hc.trans (extendStrictIsomorphism_restrict h))

/-- The original strict pushout leg is an isomorphism when the given edge
is already strictly invertible. -/
theorem isIso_pushoutInr_walkingArrowToIsomorphism (f : walkingArrow (𝟙_ V) ⟶ C)
    [IsIso (strictClassifiedEdge f)] [HasPushout (walkingArrowToIsomorphism V) f] :
    IsIso (pushout.inr (walkingArrowToIsomorphism V) f) := by
  let i := walkingArrowToIsomorphism V
  have hf : i ≫ extendStrictIsomorphism f = f ≫ 𝟙 C := by
    rw [Category.comp_id]
    exact walkingArrowToIsomorphism_extendStrictIsomorphism f
  let r : pushout i f ⟶ C := pushout.desc (extendStrictIsomorphism f) (𝟙 C) hf
  have hr : pushout.inr i f ≫ r = 𝟙 C := pushout.inr_desc _ _ _
  refine ⟨⟨r, hr, ?_⟩⟩
  apply pushout.hom_ext
  · let : Epi i := epi_walkingArrowToIsomorphism
    apply (cancel_epi i).1
    rw [← Category.assoc i, pushout.condition, Category.assoc f, ← Category.assoc (pushout.inr i f), hr,
      Category.id_comp, Category.comp_id, pushout.condition]
  · rw [← Category.assoc, hr, Category.id_comp, Category.comp_id]

end StrictInversion

section Excellent

open scoped MonoidalCategory

attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  [IsLocallyPresentable.{w} V]

local instance : HasLimitsOfSize.{w,w} V := hasLimitsOfSize_of_isLocallyPresentable
local instance : ModelCategory V := HigherToposTheory.trivialModelStructure V

/-- The weak equivalences in the trivial model are monoidal on the original base. -/
theorem trivialModel_weakEquivalences_isMonoidal : (weakEquivalences V).IsMonoidal := by
  change (isomorphisms V).IsMonoidal
  apply IsMonoidal.mk'
  intro X Y Z W f g hf hg
  let : IsIso f := hf
  let : IsIso g := hg
  exact inferInstanceAs (IsIso (f ⊗ₘ g))

local instance : (weakEquivalences V).IsMonoidal := trivialModel_weakEquivalences_isMonoidal

private theorem homotopyBase_isEquivalence : (homotopyBase V).IsEquivalence := by
  let W := weakEquivalences V
  let L := homotopyBase V
  let : (𝟭 V).IsLocalization W := Functor.IsLocalization.for_id W (by rfl)
  let : L.IsLocalization W := by
    change W.Q.IsLocalization W
    infer_instance
  exact Functor.isEquivalence_of_iso (Localization.compUniqFunctor (𝟭 V) L W)

private def homotopyUnitEquiv (A : V) : (𝟙_ V ⟶ A) ≃ (𝟙_ (localizedBase V) ⟶ (homotopyBase V).obj A) := by
  let L := homotopyBase V
  let : L.IsEquivalence := homotopyBase_isEquivalence
  exact (Functor.FullyFaithful.ofFullyFaithful L).homEquiv.trans ((asIso (ε L)).symm.homCongr (Iso.refl _))

private theorem homotopyUnitEquiv_apply (A : V) (f : 𝟙_ V ⟶ A) :
    homotopyUnitEquiv A f = ε (homotopyBase V) ≫ (homotopyBase V).map f := by
  unfold homotopyUnitEquiv
  simp

variable [SymmetricCategory V] [MonoidalClosed V]

/-- In the trivial base, a homotopy-invertible classified edge is already
a strict isomorphism. The comparison uses the original map from the tensor unit. -/
theorem isIso_strictClassifiedEdge_of_localized {C : EnrichedCat.{w,u,w} V}
    (f : walkingArrow (𝟙_ V) ⟶ C) [IsIso (localizedClassifiedEdge f)] :
    IsIso (strictClassifiedEdge f) := by
  let e := TransportEnrichment.forgetEnrichmentEquiv (homotopyBase V) C
    homotopyUnitEquiv homotopyUnitEquiv_apply
  have hMap : e.functor.map (strictClassifiedEdge f) = localizedClassifiedEdge f := by
    let a : walkingArrow (𝟙_ V) := WalkingArrow.Obj.source
    let b : walkingArrow (𝟙_ V) := WalkingArrow.Obj.target
    let x : TransportEnrichment (homotopyBase V) C := f.obj a
    let y : TransportEnrichment (homotopyBase V) C := f.obj b
    let g : 𝟙_ V ⟶ (f.obj a ⟶[V] f.obj b) := f.map a b
    exact congrArg (ForgetEnrichment.homOf (localizedBase V) (X := x) (Y := y))
      (homotopyUnitEquiv_apply _ g)
  let : IsIso (e.functor.map (strictClassifiedEdge f)) := hMap.symm ▸
    (inferInstance : IsIso (localizedClassifiedEdge f))
  exact e.fullyFaithfulFunctor.isIso_of_isIso_map (strictClassifiedEdge f)

/-- The original A.3.2.12 invertibility predicate for the trivial model.
The pushout leg is already an isomorphism of enriched categories. -/
theorem trivialModel_enrichedInvertibility [ModelCategory (EnrichedCat.{w,u,w} V)] :
    EnrichedInvertibility (V := V) := by
  intro C f _ _
  let : IsIso (strictClassifiedEdge f) := isIso_strictClassifiedEdge_of_localized f
  let : IsIso (pushout.inr (walkingArrowToIsomorphism V) f) :=
    isIso_pushoutInr_walkingArrowToIsomorphism f
  infer_instance

omit [SymmetricCategory V] [MonoidalClosed V] in
private theorem isIso_pushoutProduct_of_left (P Q : Arrow V) [IsIso P.hom] :
    IsIso (P □ Q).hom := by
  let x := CategoryTheory.Functor.PushoutObjObj.ofHasPushout (curriedTensor V) P.hom Q.hom
  have ht : IsIso ((tensorRight Q.left).map P.hom) := inferInstance
  let : IsIso x.inr := x.isPushout.isIso_inr_of_isIso ht
  have hu : IsIso ((tensorRight Q.right).map P.hom) := inferInstance
  let : IsIso (x.inr ≫ x.ι) := x.inr_ι.symm ▸ hu
  exact IsIso.of_isIso_comp_left x.inr x.ι

omit [SymmetricCategory V] [MonoidalClosed V] in
private theorem isIso_pushoutProduct_of_right (P Q : Arrow V) [IsIso Q.hom] :
    IsIso (P □ Q).hom := by
  let x := CategoryTheory.Functor.PushoutObjObj.ofHasPushout (curriedTensor V) P.hom Q.hom
  have ht : IsIso ((tensorLeft P.left).map Q.hom) := inferInstance
  let : IsIso x.inl := x.isPushout.isIso_inl_of_isIso ht
  have hu : IsIso ((tensorLeft P.right).map Q.hom) := inferInstance
  let : IsIso (x.inl ≫ x.ι) := x.inl_ι.symm ▸ hu
  exact IsIso.of_isIso_comp_left x.inl x.ι

/-- HTT A.3.2.19. An ordinary locally presentable closed symmetric monoidal
category is excellent for the trivial model. The witnesses give (A1) the
small generating families, (A2) monomorphisms and closure under products,
(A3) stability of weak equivalences under filtered colimits, (A4) the two
pushout-product tests, and (A5) strict invertibility for the actual enriched
model supplied by A.3.2.4. Closedness and symmetry give the required tensor
adjoints and colimit preservation. -/
theorem trivialModel_isExcellent :
    ∃ (I : Type w) (A B : I → V) (i : ∀ k, A k ⟶ B k),
      (ofHoms i).rlp = trivialFibrations V ∧ weakSaturation.{w} (ofHoms i) = cofibrations V ∧
      IsSmall.{w} (⊥ : MorphismProperty V) ∧
      weakSaturation.{w} (⊥ : MorphismProperty V) = trivialCofibrations V ∧
      (⊥ : MorphismProperty V).rlp = fibrations V ∧
      monomorphisms V ≤ cofibrations V ∧
      (∀ J : Type w, (cofibrations V).IsStableUnderProductsOfShape J) ∧
      (weakEquivalences V).IsStableUnderFilteredColimits.{w,w} ∧
      (∀ X : V, (tensorLeft X).IsLeftAdjoint ∧ (tensorRight X).IsLeftAdjoint) ∧
      (∀ P Q : Arrow V, Cofibration (P □ Q).hom ∧
        (WeakEquivalence P.hom ∨ WeakEquivalence Q.hom → WeakEquivalence (P □ Q).hom)) ∧
      ∃ M : ModelCategory (EnrichedCat.{w,u,w} V), letI := M
        IsLeftProper (EnrichedCat.{w,u,w} V) ∧ cofibrations _ = weakSaturation.{w} (sourceCofibrationGenerators i) ∧
        weakEquivalences _ = enrichedWeakEquivalences V ∧ EnrichedInvertibility (V := V) := by
  obtain ⟨I, A, B, i, hI, hc, hJ⟩ := trivialModelCofibrationGenerators V
  have hAll (X : V) : IsCofibrant X := trivialModelStructure_cofibration V _
  have hCof (P Q : Arrow V) : Cofibration (P □ Q).hom := trivialModelStructure_cofibration V _
  have hLeft (P Q : Arrow V) (h : WeakEquivalence P.hom) : WeakEquivalence (P □ Q).hom := by
    let : IsIso P.hom := (trivialModelStructure_weakEquivalence_iff V _).1 h
    exact (trivialModelStructure_weakEquivalence_iff V _).2 (isIso_pushoutProduct_of_left P Q)
  have hRight (P Q : Arrow V) (h : WeakEquivalence Q.hom) : WeakEquivalence (P □ Q).hom := by
    let : IsIso Q.hom := (trivialModelStructure_weakEquivalence_iff V _).1 h
    exact (trivialModelStructure_weakEquivalence_iff V _).2 (isIso_pushoutProduct_of_right P Q)
  let : (weakEquivalences V).IsStableUnderFilteredColimits.{w,w} :=
    inferInstanceAs (isomorphisms V).IsStableUnderFilteredColimits.{w,w}
  let : IsSmall.{w} (⊥ : MorphismProperty V) := by
    refine (isSmall_iff_eq_ofHoms _).2 ⟨PEmpty, PEmpty.elim, PEmpty.elim, fun k ↦ PEmpty.elim k, ?_⟩
    ext X Y f
    constructor
    · exact False.elim
    · intro hf
      obtain ⟨k, _⟩ := (ofHoms_iff _ _).1 hf
      exact k.elim
  have hJ' : weakSaturation.{w} (⊥ : MorphismProperty V) = trivialCofibrations V := by
    rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable, hJ, fibrations_llp]
  obtain ⟨_, _, M, hProper, hcof, hw, _, _⟩ := exists_enrichedModelCategory i ⊥ hc hJ hAll
    (fun P Q _ _ ↦ hCof P Q) (fun P Q _ _ ↦ hLeft P Q) (fun P Q _ _ ↦ hRight P Q)
  refine ⟨I, A, B, i, hI, hc, inferInstance, hJ', hJ, ?_, ?_, inferInstance, ?_, ?_,
    M, hProper, hcof, hw, ?_⟩
  · exact le_top
  · intro J
    exact ⟨by intros; trivial⟩
  · intro X
    exact ⟨inferInstance, inferInstance⟩
  · intro P Q
    exact ⟨hCof P Q, fun h ↦ h.elim (hLeft P Q) (hRight P Q)⟩
  · let : ModelCategory (EnrichedCat.{w,u,w} V) := M
    intro C f _ _
    exact trivialModel_enrichedInvertibility (V := V) f

end Excellent

end

end HigherToposTheory.EnrichedModel
