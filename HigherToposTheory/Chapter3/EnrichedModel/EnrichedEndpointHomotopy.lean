module

public import HigherToposTheory.Chapter3.EnrichedModel.DerivedInversion
public import Mathlib.AlgebraicTopology.ModelCategory.LeftHomotopy
public import Mathlib.AlgebraicTopology.ModelCategory.Over

/-!
# Homotopies of endpoints of invertible enriched arrows

[HTT Remark A.3.2.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=881),
April 2017, printed p. 863.
-/

@[expose] public section

open CategoryTheory CategoryTheory.EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory
open CategoryTheory.MorphismProperty

namespace HigherToposTheory.EnrichedModel

open WalkingArrow
open FilteredEnrichedColimits (castHom mapHom mapHom_transport mapHom_rfl)

noncomputable section

universe w u

attribute [local instance] enrichedCategory

set_option backward.isDefEq.respectTransparency false

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]

local notation "P" => point V
local notation "W" => walkingIsomorphism V
local notation "A" => walkingArrow (𝟙_ V)
local notation "inversionClassifier" => walkingArrowToIsomorphism V

/-- Collapse the two objects of the enriched walking isomorphism to the enriched point. -/
def walkingIsomorphismCollapse : W ⟶ P where
  obj _ := PUnit.unit
  map _ _ := 𝟙 _
  map_id _ := Category.id_comp _
  map_comp _ _ _ := by
    change (λ_ (𝟙_ V)).hom ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ (λ_ (𝟙_ V)).hom
    simp

@[reassoc (attr := simp)]
private theorem selectObject_comp_map {C D : EnrichedCat.{w,u,w} V} (x : C) (F : C ⟶ D) :
    selectObject V x ≫ F = selectObject V (F.obj x) := by
  exact point_ext' rfl

variable [ModelCategory V] [(weakEquivalences V).IsMonoidal]
  [ModelCategory (EnrichedCat.{w,u,w} V)]

/-- The collapse belongs to the actual weak-equivalence class of the enriched model. -/
theorem weakEquivalence_walkingIsomorphismCollapse
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V) :
    WeakEquivalence (walkingIsomorphismCollapse (V := V)) := by
  rw [weakEquivalence_iff, hW]
  apply enrichedWeakEquivalences_of_surjective V
  · intro y
    exact ⟨WalkingIsomorphismObject.source, Subsingleton.elim (α := PUnit) _ _⟩
  · intro x y
    exact inferInstanceAs (WeakEquivalence (𝟙 (𝟙_ V)))

variable [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

/-- The cylinder on the enriched point furnished by the original replacement of
its walking arrow into its walking isomorphism. -/
def enrichedPointCylinder
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
    {E : EnrichedCat.{w,u,w} V} (i : A ⟶ E) (e : E ⟶ W) [WeakEquivalence e] : Cylinder P where
  I := E
  i₀ := selectObject V Obj.source ≫ i
  i₁ := selectObject V Obj.target ≫ i
  π := e ≫ walkingIsomorphismCollapse
  i₀_π := by exact point_ext' rfl
  i₁_π := by exact point_ext' rfl
  weakEquivalence_π := by
    let := weakEquivalence_walkingIsomorphismCollapse hW
    infer_instance

section GoodCylinder

/-- The initial-Hom walking arrow is the coproduct of its two enriched points. -/
private def walkingArrowInitialEndpointIsColimit :
    IsColimit (BinaryCofan.mk
      (selectObject V (C := walkingArrow.{w,w,u} (⊥_ V)) Obj.source)
      (selectObject V (C := walkingArrow.{w,w,u} (⊥_ V)) Obj.target)) := by
  refine BinaryCofan.IsColimit.mk _
    (fun f g ↦ WalkingArrow.desc (⊥_ V) (f.obj PUnit.unit) (g.obj PUnit.unit)
      (initial.to _)) ?_ ?_ ?_
  · intro T f g
    exact point_ext' rfl
  · intro T f g
    exact point_ext' rfl
  · intro T f g m hm₁ hm₂
    refine WalkingArrow.ext (⊥_ V) ?_ ?_ ?_
    · exact congrArg (fun k : point V ⟶ T ↦ k.obj PUnit.unit) hm₁
    · exact congrArg (fun k : point V ⟶ T ↦ k.obj PUnit.unit) hm₂
    · exact initialIsInitial.hom_ext _ _

variable {I : Type w} {S T : I → V} {g : ∀ j, S j ⟶ T j}

omit [(weakEquivalences V).IsMonoidal] in
/-- The inclusion of the two endpoints into the unit-Hom walking arrow is a cofibration. -/
private theorem walkingArrowInitialToUnit_cofibration
    (hV : weakSaturation.{w} (ofHoms g) = cofibrations V)
    (hE : weakSaturation.{w} (ofHoms (enrichedGenerator.{w,w,u} S T g)) =
      cofibrations (EnrichedCat.{w,u,w} V))
    (hUnit : IsCofibrant (𝟙_ V)) :
    Cofibration (walkingArrowMap.{w,w,u} (initial.to (𝟙_ V))) := by
  rw [cofibration_iff, ← trivialFibrations_llp]
  intro B C p hp
  have hrlp : (ofHoms (enrichedGenerator.{w,w,u} S T g)).rlp p := by
    rw [← rlp_weakSaturation.{w}, hE, cofibrations_rlp]
    exact hp
  have hpHom (x y : B) : (ofHoms g).rlp (p.map x y) := by
    intro X Y j hj
    obtain ⟨t, ht⟩ := (ofHoms_iff g j).mp hj
    have h := lifts_on_hom_of_lifts_walkingArrow p (g t) (hrlp _ ⟨some t⟩) x y
    exact (HasLiftingProperty.iff_of_arrow_iso_left (eqToIso ht.symm) _).1 h
  refine ⟨?_⟩
  intro a b s
  let x := a.obj Obj.source
  let y := a.obj Obj.target
  have hx : b.obj Obj.source = p.obj x :=
    (congrArg (fun h : walkingArrow (⊥_ V) ⟶ C ↦ h.obj Obj.source) s.w).symm
  have hy : b.obj Obj.target = p.obj y :=
    (congrArg (fun h : walkingArrow (⊥_ V) ⟶ C ↦ h.obj Obj.target) s.w).symm
  let hs : CommSq (initial.to (x ⟶[V] y)) (initial.to (𝟙_ V)) (p.map x y)
      (mapHom b hx hy) := ⟨initialIsInitial.hom_ext _ _⟩
  have hpXY := hpHom x y
  rw [← rlp_weakSaturation.{w}, hV] at hpXY
  obtain ⟨m⟩ := ((hpXY _ ((cofibration_iff _).mp hUnit)).sq_hasLift hs).exists_lift
  let l : walkingArrow (𝟙_ V) ⟶ B := WalkingArrow.desc (𝟙_ V) x y m.l
  refine CommSq.HasLift.mk' { l := l, fac_left := ?_, fac_right := ?_ }
  · apply WalkingArrow.ext (⊥_ V) (F := walkingArrowMap _ ≫ l) (G := a) rfl rfl
    exact initialIsInitial.hom_ext _ _
  · apply WalkingArrow.ext (𝟙_ V) (F := l ≫ p) (G := b) hx.symm hy.symm
    change (m.l ≫ p.map x y) ≫ castHom hx.symm hy.symm = b.map Obj.source Obj.target
    rw [m.fac_right]
    exact (mapHom_transport b hx hy hx.symm hy.symm).trans (mapHom_rfl _ _ _)

omit [(weakEquivalences V).IsMonoidal] in
/-- The original endpoints of a cofibrant extension of the walking arrow
give a cofibration out of the chosen coproduct of two points. -/
private theorem coprodWalkingArrowEndpoints_comp_cofibration
    (hV : weakSaturation.{w} (ofHoms g) = cofibrations V)
    (hE : weakSaturation.{w} (ofHoms (enrichedGenerator.{w,w,u} S T g)) =
      cofibrations (EnrichedCat.{w,u,w} V))
    (hUnit : IsCofibrant (𝟙_ V))
    {E : EnrichedCat.{w,u,w} V} (i : walkingArrow (𝟙_ V) ⟶ E) (hi : Cofibration i) :
    Cofibration (coprod.desc (selectObject V Obj.source ≫ i) (selectObject V Obj.target ≫ i)) := by
  let c := coprodIsCoprod (point.{w,w,u} V) (point.{w,w,u} V)
  let h := walkingArrowInitialEndpointIsColimit (V := V)
  let e := c.coconePointUniqueUpToIso h
  let j := walkingArrowMap.{w,w,u} (initial.to (𝟙_ V))
  have hl : coprod.inl ≫ e.hom = selectObject V Obj.source :=
    IsColimit.comp_coconePointUniqueUpToIso_hom c h ⟨WalkingPair.left⟩
  have hr : coprod.inr ≫ e.hom = selectObject V Obj.target :=
    IsColimit.comp_coconePointUniqueUpToIso_hom c h ⟨WalkingPair.right⟩
  have he : coprod.desc (selectObject V Obj.source ≫ i) (selectObject V Obj.target ≫ i) =
      e.hom ≫ j ≫ i := by
    apply coprod.hom_ext
    · rw [coprod.inl_desc, ← Category.assoc coprod.inl e.hom (j ≫ i), hl, ← Category.assoc]
      exact congrArg (fun k : P ⟶ A ↦ k ≫ i) (point_ext' rfl)
    · rw [coprod.inr_desc, ← Category.assoc coprod.inr e.hom (j ≫ i), hr, ← Category.assoc]
      exact congrArg (fun k : P ⟶ A ↦ k ≫ i) (point_ext' rfl)
  rw [he]
  have : Cofibration j := walkingArrowInitialToUnit_cofibration hV hE hUnit
  have : Cofibration i := hi
  infer_instance


/-- The two literal endpoint maps exhibit the replacement as a good cylinder
for the enriched point in the original generated model. -/
theorem enrichedPointCylinder_isGood
    (hV : weakSaturation.{w} (ofHoms g) = cofibrations V)
    (hE : weakSaturation.{w} (ofHoms (enrichedGenerator.{w,w,u} S T g)) =
      cofibrations (EnrichedCat.{w,u,w} V))
    (hUnit : IsCofibrant (𝟙_ V))
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
    {E : EnrichedCat.{w,u,w} V} (i : A ⟶ E) (e : E ⟶ W)
    [Cofibration i] [WeakEquivalence e] : (enrichedPointCylinder hW i e).IsGood :=
  ⟨coprodWalkingArrowEndpoints_comp_cofibration hV hE hUnit i inferInstance⟩

end GoodCylinder

/-- The composite classifier obtained by making the given arrow the identity of `d`. -/
def identityArrowClassifier {D : EnrichedCat.{w,u,w} V} (d : D) : A ⟶ D :=
  inversionClassifier ≫ walkingIsomorphismCollapse ≫ selectObject V d

omit [ModelCategory V] [(weakEquivalences V).IsMonoidal] [ModelCategory (EnrichedCat.{w,u,w} V)] in
@[simp] theorem identityArrowClassifier_obj {D : EnrichedCat.{w,u,w} V} (d : D) (a : A) :
    (identityArrowClassifier d).obj a = d := rfl

omit [ModelCategory V] [(weakEquivalences V).IsMonoidal] [ModelCategory (EnrichedCat.{w,u,w} V)] in
/-- The collapsing classifier is exactly the classifier of the strict identity. -/
theorem identityArrowClassifier_eq_desc {D : EnrichedCat.{w,u,w} V} (d : D) :
    identityArrowClassifier d = WalkingArrow.desc (𝟙_ V) d d (eId V d) := by
  refine WalkingArrow.ext (𝟙_ V) (F := identityArrowClassifier d)
    (G := WalkingArrow.desc (𝟙_ V) d d (eId V d)) rfl rfl ?_
  change (𝟙 (𝟙_ V) ≫ (𝟙 (𝟙_ V) ≫ eId V d)) ≫ 𝟙 _ = eId V d
  simp

/-- The inversion inclusion is a trivial cofibration for an original invertible edge. -/
theorem enrichedInversionUnit_isTrivialCofibration
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
    (hProper : IsLeftProper (EnrichedCat.{w,u,w} V)) (hInv : EnrichedInvertibility (V := V))
    {E C : EnrichedCat.{w,u,w} V} (i : A ⟶ E) (e : E ⟶ W) (he : i ≫ e = inversionClassifier)
    [Cofibration i] [WeakEquivalence e] (f : A ⟶ C) [IsIso (localizedClassifiedEdge f)] :
    trivialCofibrations (EnrichedCat.{w,u,w} V) (pushout.inr i f) :=
  (mem_trivialCofibrations_iff _).2
    ⟨inferInstance, (enrichedInvertibility_iff_derived hW hProper i e he).1 hInv f⟩

private theorem liftInversionUnit
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
    (hProper : IsLeftProper (EnrichedCat.{w,u,w} V)) (hInv : EnrichedInvertibility (V := V))
    {E C D : EnrichedCat.{w,u,w} V} (i : A ⟶ E) (e : E ⟶ W) (he : i ≫ e = inversionClassifier)
    [Cofibration i] [WeakEquivalence e] (f : A ⟶ C) [IsIso (localizedClassifiedEdge f)]
    (F : C ⟶ D) [Fibration F] (b : pushout i f ⟶ D) (hb : pushout.inr i f ≫ b = F) :
    ∃ r : pushout i f ⟶ C, pushout.inr i f ≫ r = 𝟙 C ∧ r ≫ F = b := by
  have h := (mem_trivialCofibrations_iff _).1 (enrichedInversionUnit_isTrivialCofibration
    hW hProper hInv i e he f)
  let : Cofibration (pushout.inr i f) := h.1
  let : WeakEquivalence (pushout.inr i f) := h.2
  let sq : CommSq (𝟙 C) (pushout.inr i f) F b := ⟨by simpa using hb.symm⟩
  obtain ⟨lift⟩ := (inferInstance : HasLiftingProperty (pushout.inr i f) F).sq_hasLift sq |>.exists_lift
  exact ⟨lift.l, lift.fac_left, lift.fac_right⟩

private def endpointHomotopyOfRetraction
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
    {E C : EnrichedCat.{w,u,w} V} (i : A ⟶ E) (e : E ⟶ W) [WeakEquivalence e]
    (f : A ⟶ C) (r : pushout i f ⟶ C) (hr : pushout.inr i f ≫ r = 𝟙 C) :
    (enrichedPointCylinder hW i e).LeftHomotopy
      (selectObject V (f.obj Obj.source)) (selectObject V (f.obj Obj.target)) where
  h := pushout.inl i f ≫ r
  h₀ := by
    change (selectObject V Obj.source ≫ i) ≫ pushout.inl i f ≫ r = _
    rw [Category.assoc, pushout.condition_assoc, hr, Category.comp_id, selectObject_comp_map]
  h₁ := by
    change (selectObject V Obj.target ≫ i) ≫ pushout.inl i f ≫ r = _
    rw [Category.assoc, pushout.condition_assoc, hr, Category.comp_id, selectObject_comp_map]

/-- A fibrant enriched category contains the original endpoint homotopy induced
by a retraction of its inversion pushout inclusion. -/
theorem enrichedEndpointHomotopy
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
    (hProper : IsLeftProper (EnrichedCat.{w,u,w} V)) (hInv : EnrichedInvertibility (V := V))
    {E C : EnrichedCat.{w,u,w} V} [IsFibrant C] (i : A ⟶ E) (e : E ⟶ W) (he : i ≫ e = inversionClassifier)
    [Cofibration i] [WeakEquivalence e] (f : A ⟶ C) [IsIso (localizedClassifiedEdge f)] :
    ∃ (r : pushout i f ⟶ C) (H : (enrichedPointCylinder hW i e).LeftHomotopy
      (selectObject V (f.obj Obj.source)) (selectObject V (f.obj Obj.target))),
      pushout.inr i f ≫ r = 𝟙 C ∧ H.h = pushout.inl i f ≫ r := by
  obtain ⟨r, hr, _⟩ := liftInversionUnit hW hProper hInv i e he f
    (terminal.from C) (terminal.from (pushout i f)) (terminal.hom_ext _ _)
  exact ⟨r, endpointHomotopyOfRetraction hW i e f r hr, hr, rfl⟩

/-- The two original endpoint maps lie over the same selected object when the
classifier is sent to a strict identity. -/
def relativeEndpoint {C D : EnrichedCat.{w,u,w} V}
    (F : C ⟶ D) (f : A ⟶ C) (d : D) (hFf : f ≫ F = identityArrowClassifier d) (a : A) :
    Over.mk (selectObject V d) ⟶ Over.mk F :=
  Over.homMk (selectObject V (f.obj a)) <| by
    have h : F.obj (f.obj a) = d := congrArg (fun k : A ⟶ D ↦ k.obj a) hFf
    exact (selectObject_comp_map _ _).trans (congrArg (selectObject V) h)

/-- The replacement cylinder, in the actual slice over the enriched target. -/
def enrichedPointCylinderOver
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
    {E D : EnrichedCat.{w,u,w} V} (i : A ⟶ E) (e : E ⟶ W) [WeakEquivalence e] (d : D) :
    Cylinder (Over.mk (selectObject V d)) :=
  let Q := enrichedPointCylinder hW i e
  { I := Over.mk (Q.π ≫ selectObject V d)
    i₀ := Over.homMk Q.i₀ (by simp)
    i₁ := Over.homMk Q.i₁ (by simp)
    π := Over.homMk Q.π rfl
    i₀_π := by apply Over.OverMorphism.ext; exact Q.i₀_π
    i₁_π := by apply Over.OverMorphism.ext; exact Q.i₁_π
    weakEquivalence_π := (weakEquivalences_over_iff D _).2 Q.weakEquivalence_π }

/-- HTT Remark A.3.2.15, relative form. An enriched fibration carrying the given
invertible arrow to a strict identity gives a left homotopy of its original
endpoint maps in the slice over the enriched target. -/
theorem enrichedEndpointHomotopy_over
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
    (hProper : IsLeftProper (EnrichedCat.{w,u,w} V)) (hInv : EnrichedInvertibility (V := V))
    {E C D : EnrichedCat.{w,u,w} V} (i : A ⟶ E) (e : E ⟶ W) (he : i ≫ e = inversionClassifier)
    [Cofibration i] [WeakEquivalence e] (f : A ⟶ C) [IsIso (localizedClassifiedEdge f)]
    (F : C ⟶ D) [Fibration F] (d : D) (hFf : f ≫ F = identityArrowClassifier d) :
    Nonempty ((enrichedPointCylinderOver hW i e d).LeftHomotopy
      (relativeEndpoint F f d hFf Obj.source) (relativeEndpoint F f d hFf Obj.target)) := by
  let Q := enrichedPointCylinder hW i e
  have hglue : i ≫ (Q.π ≫ selectObject V d) = f ≫ F := calc
    _ = (i ≫ e) ≫ walkingIsomorphismCollapse ≫ selectObject V d := by
      change i ≫ (e ≫ walkingIsomorphismCollapse) ≫ selectObject V d = _
      simp only [Category.assoc]
    _ = f ≫ F := by rw [he, hFf]; rfl
  let b := pushout.desc (Q.π ≫ selectObject V d) F hglue
  obtain ⟨r, hr, hrF⟩ := liftInversionUnit hW hProper hInv i e he f F b (pushout.inr_desc ..)
  let H := endpointHomotopyOfRetraction hW i e f r hr
  refine ⟨{ h := Over.homMk H.h ?_, h₀ := ?_, h₁ := ?_ }⟩
  · change (pushout.inl i f ≫ r) ≫ F = Q.π ≫ selectObject V d
    rw [Category.assoc, hrF]
    exact pushout.inl_desc ..
  · apply Over.OverMorphism.ext
    exact H.h₀
  · apply Over.OverMorphism.ext
    exact H.h₁

end

end HigherToposTheory.EnrichedModel
