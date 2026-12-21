module

public import HigherToposTheory.Chapter3.EnrichedModel.DerivedInversion
public import HigherToposTheory.Chapter3.EnrichedModel.StrictInversionFibrantReplacement
public import HigherToposTheory.Chapter3.EnrichedModel.ChangeOfBaseQuillen

/-!
# Transfer of the enriched invertibility hypothesis

[HTT Lemma A.3.2.20](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=882),
April 2017, printed p. 864.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace HigherToposTheory.EnrichedModel
open WalkingArrow (Obj)

noncomputable section

universe w u u'

attribute [local instance] enrichedCategory
set_option backward.isDefEq.respectTransparency false

variable {V : Type u} {W : Type u'} [Category.{w} V] [Category.{w} W]
  [MonoidalCategory V] [MonoidalCategory W]
  {F : V ⥤ W} {G : W ⥤ V} [F.Monoidal] (a : F ⊣ G)

section WalkingObjects

variable [HasInitial V] [HasInitial W]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [∀ X : W, PreservesColimit (Functor.empty.{0} W) (tensorLeft X)]
  [∀ X : W, PreservesColimit (Functor.empty.{0} W) (tensorRight X)]

private def walkingArrowIntoChangeBase :
    walkingArrow.{w,w,u'} (𝟙_ W) ⟶ (changeBase F).obj (walkingArrow.{w,w,u} (𝟙_ V)) :=
  WalkingArrow.desc (𝟙_ W) (show walkingArrow (𝟙_ V) from Obj.source)
    (show walkingArrow (𝟙_ V) from Obj.target) (ε F)

include a in
private theorem isIso_walkingArrowIntoChangeBase : IsIso (walkingArrowIntoChangeBase (F := F)) := by
  let : F.IsLeftAdjoint := ⟨_, ⟨a⟩⟩
  apply isIso_of_bijective_of_hom_isIso
  · constructor
    · rintro (_ | _) (_ | _) h <;> first | rfl | cases h
    · rintro (_ | _)
      · exact ⟨Obj.source, rfl⟩
      · exact ⟨Obj.target, rfl⟩
  · rintro (_ | _) (_ | _)
    · change IsIso (ε F ≫ F.map (𝟙 (𝟙_ V)))
      rw [F.map_id, Category.comp_id]
      infer_instance
    · change IsIso (ε F)
      infer_instance
    · change IsIso (initial.to (F.obj (⊥_ V)))
      exact isIso_of_isInitial initialIsInitial (initialIsInitial.isInitialObj F _) _
    · change IsIso (ε F ≫ F.map (𝟙 (𝟙_ V)))
      rw [F.map_id, Category.comp_id]
      infer_instance

private def walkingIsoIntoChangeBase :
    walkingIsomorphism.{w,u'} W ⟶ (changeBase F).obj (walkingIsomorphism.{w,u} V) where
  obj
    | .source => .source
    | .target => .target
  map _ _ := ε F
  map_id _ := by
    change 𝟙 _ ≫ ε F = ε F ≫ F.map (𝟙 (𝟙_ V))
    rw [Category.id_comp, F.map_id, Category.comp_id]
  map_comp _ _ _ := by
    change (λ_ (𝟙_ W)).hom ≫ ε F =
      (ε F ⊗ₘ ε F) ≫ μ F _ _ ≫ F.map (λ_ (𝟙_ V)).hom
    rw [← Functor.LaxMonoidal.tensorUnit_whiskerLeft_comp_leftUnitor_hom]
    exact (leftUnitor_naturality (ε F)).symm

private instance : IsIso (walkingIsoIntoChangeBase (F := F)) := by
  apply isIso_of_bijective_of_hom_isIso
  · constructor
    · rintro (_ | _) (_ | _) h <;> first | rfl | cases h
    · rintro (_ | _)
      · exact ⟨WalkingIsomorphismObject.source, rfl⟩
      · exact ⟨WalkingIsomorphismObject.target, rfl⟩
  · intro x y
    change IsIso (ε F)
    infer_instance

private theorem walkingObjects_square :
    walkingArrowToIsomorphism W ≫ walkingIsoIntoChangeBase (F := F) =
      walkingArrowIntoChangeBase (F := F) ≫ (changeBase F).map (walkingArrowToIsomorphism V) := by
  refine WalkingArrow.ext (𝟙_ W) (F := _) (G := _) rfl rfl ?_
  change (𝟙 _ ≫ ε F) ≫ 𝟙 _ = ε F ≫ F.map (𝟙 (𝟙_ V))
  rw [F.map_id, Category.id_comp, Category.comp_id]

end WalkingObjects

section LocalizedAdjunction

variable [ModelCategory V] [ModelCategory W]
  [(weakEquivalences V).IsMonoidal] [(weakEquivalences W).IsMonoidal]
  (h : IsQuillenAdjunction a) (hcof : ∀ X : V, IsCofibrant X)

private abbrev rightEnriched : EnrichedCat.{w,u',w} W ⥤ EnrichedCat.{w,u,w} V :=
  letI := a.rightAdjointLaxMonoidal
  changeBase G

private abbrev HoCat {M : Type*} [Category* M] [MonoidalCategory M] [ModelCategory M]
    [(weakEquivalences M).IsMonoidal] (C : EnrichedCat M) :=
  ForgetEnrichment (localizedBase M) (TransportEnrichment (homotopyBase M) C)

private def localizedRightToTarget (D : EnrichedCat.{w,u',w} W) :
    HoCat ((rightEnriched a).obj D) ⥤ HoCat D :=
  homotopyChangeBase h hcof ((rightEnriched a).obj D) ⋙
    forgetHo ((changeBaseAdjunction.{w,u,u',w} a).counit.app D)

private theorem localizedRightToTarget_map (D : EnrichedCat.{w,u',w} W) (x y : D)
    (f : 𝟙_ V ⟶ G.obj (x ⟶[W] y)) :
    (localizedRightToTarget a h hcof D).map
      (ForgetEnrichment.homOf (localizedBase V) (X := (show TransportEnrichment (homotopyBase V) ((rightEnriched a).obj D) from x))
        (Y := (show TransportEnrichment (homotopyBase V) ((rightEnriched a).obj D) from y)) (ε (homotopyBase V) ≫ (homotopyBase V).map f)) =
    ForgetEnrichment.homOf (localizedBase W)
      (X := (show TransportEnrichment (homotopyBase W) D from x))
      (Y := (show TransportEnrichment (homotopyBase W) D from y))
      (ε (homotopyBase W) ≫ (homotopyBase W).map (ε F ≫ F.map f ≫ a.counit.app (x ⟶[W] y))) := by
  let K := localizedChangeBase h hcof
  let ev := (localizedChangeBaseIso h hcof).hom
  let QV := homotopyBase V
  let QW := homotopyBase W
  let Z := x ⟶[W] y
  change ForgetEnrichment.homOf (localizedBase W) (X := (show TransportEnrichment QW D from x))
      (Y := (show TransportEnrichment QW D from y))
        ((((ε K ≫ K.map (ε QV ≫ QV.map f)) ≫ ev.app (G.obj Z)) ≫ 𝟙 _) ≫
          QW.map (a.counit.app Z)) =
    ForgetEnrichment.homOf (localizedBase W)
      (X := (show TransportEnrichment QW D from x))
      (Y := (show TransportEnrichment QW D from y))
      (ε QW ≫ QW.map (ε F ≫ F.map f ≫ a.counit.app Z))
  congr 1
  have hnat := ev.naturality_assoc f (QW.map (a.counit.app Z))
  change K.map (QV.map f) ≫ ev.app (G.obj Z) ≫ QW.map (a.counit.app Z) =
    ev.app (𝟙_ V) ≫ QW.map (F.map f) ≫ QW.map (a.counit.app Z) at hnat
  have hu := NatTrans.IsMonoidal.unit (τ := ev)
  change (ε K ≫ K.map (ε QV)) ≫ ev.app (𝟙_ V) = ε QW ≫ QW.map (ε F) at hu
  simp only [K.map_comp, QW.map_comp, Category.comp_id, Category.assoc, hnat]
  simp only [← Category.assoc, hu]

include h in
omit [MonoidalCategory V] [MonoidalCategory W] [F.Monoidal]
    [(weakEquivalences V).IsMonoidal] [(weakEquivalences W).IsMonoidal] in
private theorem right_isFibrant (Z : W) [IsFibrant Z] : IsFibrant (G.obj Z) := by
  let : G.IsRightAdjoint := ⟨_, ⟨a⟩⟩
  apply (isFibrant_iff_of_isTerminal (G.map (terminal.from Z))
    (terminalIsTerminal.isTerminalObj G _)).2
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro X Y f hf
  apply (a.hasLiftingProperty_iff f (terminal.from Z)).1
  exact (show (trivialCofibrations W).rlp (terminal.from Z) by
    rw [trivialCofibrations_rlp]
    exact mem_fibrations _) _ (h.map_trivialCofibration f hf)

private def localizedMate (X : V) (Z : W) [IsCofibrant X] [IsFibrant Z] :
    ((homotopyBase V).obj X ⟶ (homotopyBase V).obj (G.obj Z)) ≃
      ((homotopyBase W).obj (F.obj X) ⟶ (homotopyBase W).obj Z) :=
  ((Iso.refl _).homCongr (asIso (h.rightComparison.app Z))).trans
    ((h.derivedAdjunction.homEquiv _ _).symm.trans
      ((asIso (h.leftComparison.app X)).homCongr (Iso.refl _)))

omit [F.Monoidal] in
private theorem localizedMate_map (X : V) (Z : W) [IsCofibrant X] [IsFibrant Z]
    (f : X ⟶ G.obj Z) :
    localizedMate _ h X Z ((homotopyBase V).map f) =
      (homotopyBase W).map ((a.homEquiv X Z).symm f) := by
  let g := (a.homEquiv X Z).symm f
  have hg := h.derived_homEquiv g
  rw [show (a.homEquiv X Z) g = f from (a.homEquiv X Z).apply_symm_apply f] at hg
  change (asIso (h.leftComparison.app X)).inv ≫
    (h.derivedAdjunction.homEquiv _ _).symm
      (𝟙 _ ≫ (weakEquivalences V).Q.map f ≫ h.rightComparison.app Z) ≫ 𝟙 _ =
    (weakEquivalences W).Q.map g
  rw [Category.id_comp, ← hg, Equiv.symm_apply_apply]
  simp

private theorem homotopyBase_epsilon (M : Type*) [Category* M] [MonoidalCategory M]
    [ModelCategory M] [(weakEquivalences M).IsMonoidal] :
    ε (homotopyBase M) = 𝟙 _ := rfl

private def localizedUnitHomEquiv (Z : W) [IsFibrant Z] :
    (𝟙_ (localizedBase V) ⟶ (homotopyBase V).obj (G.obj Z)) ≃
      (𝟙_ (localizedBase W) ⟶ (homotopyBase W).obj Z) :=
  letI := hcof (𝟙_ V)
  (localizedMate a h (𝟙_ V) Z).trans
    ((asIso ((homotopyBase W).map (ε F))).symm.homCongr (Iso.refl _))

private theorem localizedUnitHomEquiv_map (Z : W) [IsFibrant Z] (f : 𝟙_ V ⟶ G.obj Z) :
    localizedUnitHomEquiv a h hcof Z ((homotopyBase V).map f) =
      (homotopyBase W).map (ε F ≫ (a.homEquiv (𝟙_ V) Z).symm f) := by
  let : IsCofibrant (𝟙_ V) := hcof _
  change (homotopyBase W).map (ε F) ≫ localizedMate a h (𝟙_ V) Z ((homotopyBase V).map f) ≫ 𝟙 _ = _
  rw [localizedMate_map, Category.comp_id, Functor.map_comp]

private theorem localizedRightToTarget_homTo (D : EnrichedCat.{w,u',w} W)
    (hFibrant : ∀ x y : D, IsFibrant (x ⟶[W] y))
    {X Y : HoCat ((rightEnriched a).obj D)} (f : X ⟶ Y) :
    let x : D := X
    let y : D := Y
    letI := hFibrant x y
    ForgetEnrichment.homTo (localizedBase W) ((localizedRightToTarget a h hcof D).map f) =
      localizedUnitHomEquiv a h hcof (x ⟶[W] y) (ForgetEnrichment.homTo (localizedBase V) f) := by
  dsimp only
  let x : D := X
  let y : D := Y
  let Z := x ⟶[W] y
  let : IsFibrant Z := hFibrant x y
  let : IsFibrant (G.obj Z) := right_isFibrant a h Z
  let : IsCofibrant (𝟙_ V) := hcof _
  obtain ⟨g, hg⟩ := map_surjective_of_isLocalization (weakEquivalences V).Q (𝟙_ V) (G.obj Z)
    (ForgetEnrichment.homTo (localizedBase V) f)
  change (homotopyBase V).map g = ForgetEnrichment.homTo (localizedBase V) f at hg
  have hf : ForgetEnrichment.homOf (localizedBase V) (X := X) (Y := Y)
      (ε (homotopyBase V) ≫ (homotopyBase V).map g) = f := by
    rw [homotopyBase_epsilon, Category.id_comp, hg, ForgetEnrichment.homOf_homTo]
  rw [← hf, localizedRightToTarget_map a h hcof D x y g]
  simp only [ForgetEnrichment.homTo_homOf, homotopyBase_epsilon, Category.id_comp,
    localizedUnitHomEquiv_map, Adjunction.homEquiv_counit]
  rfl

private theorem localizedRightToTarget_bijective (D : EnrichedCat.{w,u',w} W)
    (hFibrant : ∀ x y : D, IsFibrant (x ⟶[W] y))
    (X Y : HoCat ((rightEnriched a).obj D)) :
    Function.Bijective ((localizedRightToTarget a h hcof D).map (X := X) (Y := Y)) := by
  let x : D := X
  let y : D := Y
  let : IsFibrant (x ⟶[W] y) := hFibrant x y
  let e := localizedUnitHomEquiv a h hcof (x ⟶[W] y)
  constructor
  · intro f g hh
    have hh' := congrArg (ForgetEnrichment.homTo (localizedBase W)) hh
    rw [localizedRightToTarget_homTo a h hcof D hFibrant,
      localizedRightToTarget_homTo a h hcof D hFibrant] at hh'
    exact congrArg (ForgetEnrichment.homOf (localizedBase V)) (e.injective hh')
  · intro f
    let g := ForgetEnrichment.homOf (localizedBase V) (X := X) (Y := Y)
      (e.symm (ForgetEnrichment.homTo (localizedBase W) f))
    refine ⟨g, ?_⟩
    have hh := localizedRightToTarget_homTo a h hcof D hFibrant g
    have hg : ForgetEnrichment.homTo (localizedBase V) g =
        e.symm (ForgetEnrichment.homTo (localizedBase W) f) := ForgetEnrichment.homTo_homOf _ _
    rw [hg] at hh
    change _ = e (e.symm (ForgetEnrichment.homTo (localizedBase W) f)) at hh
    rw [e.apply_symm_apply] at hh
    exact congrArg (ForgetEnrichment.homOf (localizedBase W)) hh

end LocalizedAdjunction

section Counit

variable [HasInitial V] [HasInitial W]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [∀ X : W, PreservesColimit (Functor.empty.{0} W) (tensorLeft X)]
  [∀ X : W, PreservesColimit (Functor.empty.{0} W) (tensorRight X)]

private def rightClassifyingArrow {D : EnrichedCat.{w,u',w} W}
    (f : walkingArrow (𝟙_ W) ⟶ D) :
    walkingArrow (𝟙_ V) ⟶ (rightEnriched a).obj D :=
  letI := a.rightAdjointLaxMonoidal
  WalkingArrow.desc (𝟙_ V) (f.obj Obj.source) (f.obj Obj.target)
    ((a.homEquiv _ _) (η F ≫ f.map Obj.source Obj.target))

private theorem walkingArrow_counit {D : EnrichedCat.{w,u',w} W}
    (f : walkingArrow (𝟙_ W) ⟶ D) :
    walkingArrowIntoChangeBase (F := F) ≫
      (changeBase F).map (rightClassifyingArrow a f) ≫
        (changeBaseAdjunction.{w,u,u',w} a).counit.app D = f := by
  refine WalkingArrow.ext (𝟙_ W) (F := _) (G := _) rfl rfl ?_
  change (ε F ≫ F.map ((a.homEquiv _ _) (η F ≫ f.map Obj.source Obj.target)) ≫
    a.counit.app (f.obj Obj.source ⟶[W] f.obj Obj.target)) ≫ 𝟙 _ = f.map Obj.source Obj.target
  rw (config := {transparency := .default}) [Category.comp_id, ← Adjunction.homEquiv_counit, Equiv.symm_apply_apply,
    Functor.Monoidal.ε_η_assoc]

variable [ModelCategory V] [ModelCategory W]
  [(weakEquivalences V).IsMonoidal] [(weakEquivalences W).IsMonoidal]
  (h : IsQuillenAdjunction a) (hcof : ∀ X : V, IsCofibrant X)

include h hcof in
/-- The actual right-adjoint edge is invertible if the original edge is, provided
the Hom objects of its original target category are fibrant. -/
private theorem isIso_localizedClassifiedEdge_right {D : EnrichedCat.{w,u',w} W}
    (hFibrant : ∀ x y : D, IsFibrant (x ⟶[W] y))
    (f : walkingArrow (𝟙_ W) ⟶ D) [IsIso (localizedClassifiedEdge f)] :
    IsIso (localizedClassifiedEdge (rightClassifyingArrow a f)) := by
  let T := localizedRightToTarget a h hcof D
  let : T.Full := ⟨fun {X Y} ↦ (localizedRightToTarget_bijective a h hcof D hFibrant X Y).2⟩
  let : T.Faithful := ⟨fun {X Y} ↦ (localizedRightToTarget_bijective a h hcof D hFibrant X Y).1⟩
  let x := f.obj Obj.source
  let y := f.obj Obj.target
  let z : 𝟙_ W ⟶ (x ⟶[W] y) := f.map Obj.source Obj.target
  let g : 𝟙_ V ⟶ G.obj (x ⟶[W] y) := (a.homEquiv _ _) (η F ≫ z)
  have he := localizedRightToTarget_map a h hcof D x y g
  have hg : ε F ≫ F.map g ≫ a.counit.app (x ⟶[W] y) = z := by
    dsimp [g]
    rw [← Adjunction.homEquiv_counit, Equiv.symm_apply_apply, Functor.Monoidal.ε_η_assoc]
  rw [hg] at he
  have hm : T.map (localizedClassifiedEdge (rightClassifyingArrow a f)) =
      localizedClassifiedEdge f := he
  let : IsIso (T.map (localizedClassifiedEdge (rightClassifyingArrow a f))) := hm.symm ▸ inferInstance
  exact isIso_of_reflects_iso _ T

end Counit

section Transfer

variable [ModelCategory V] [ModelCategory W]
  [(weakEquivalences V).IsMonoidal] [(weakEquivalences W).IsMonoidal]
  [HasInitial V] [HasInitial W]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [∀ X : W, PreservesColimit (Functor.empty.{0} W) (tensorLeft X)]
  [∀ X : W, PreservesColimit (Functor.empty.{0} W) (tensorRight X)]
  [ModelCategory (EnrichedCat.{w,u,w} V)] [ModelCategory (EnrichedCat.{w,u',w} W)]
  {I : Type w} {A B : I → V} {i : ∀ k, A k ⟶ B k}
  {J : Type w} {A' B' : J → W} {j : ∀ k, A' k ⟶ B' k}
  (baseCofV : weakSaturation.{w} (ofHoms i) = cofibrations V)
  (baseCofW : weakSaturation.{w} (ofHoms j) = cofibrations W)
  (catCofV : cofibrations (EnrichedCat.{w,u,w} V) =
    weakSaturation.{w} (ofHoms (enrichedGenerator.{w,w,u} A B i)))
  (catCofW : cofibrations (EnrichedCat.{w,u',w} W) =
    weakSaturation.{w} (ofHoms (enrichedGenerator.{w,w,u'} A' B' j)))
  (catWeakV : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
  (catWeakW : weakEquivalences (EnrichedCat.{w,u',w} W) = enrichedWeakEquivalences W)
  (h : IsQuillenAdjunction a) (hcof : ∀ X : V, IsCofibrant X)
  (hProperV : IsLeftProper (EnrichedCat.{w,u,w} V))
  (hProperW : IsLeftProper (EnrichedCat.{w,u',w} W))

include baseCofV baseCofW catCofV catCofW catWeakV catWeakW h hcof hProperV hProperW in
/-- The transfer on a fibrant target category uses the original counit and
the pushout of the left adjoint's image of the source inversion unit. -/
theorem weakEquivalence_inversion_of_changeBase_fibrant
    (hInvert : EnrichedInvertibility (V := V))
    {D : EnrichedCat.{w,u',w} W} [IsFibrant D] (f : walkingArrow (𝟙_ W) ⟶ D)
    [Cofibration f] [IsIso (localizedClassifiedEdge f)] :
    WeakEquivalence (pushout.inr (walkingArrowToIsomorphism W) f) := by
  let L := changeBase.{w,u,u',w} F
  let A := changeBaseAdjunction.{w,u,u',w} a
  let : L.IsLeftAdjoint := ⟨_, ⟨A⟩⟩
  let hQ := changeBase_isQuillenAdjunction baseCofV baseCofW catCofV catCofW catWeakV catWeakW h hcof
  let g := rightClassifyingArrow a f
  let : IsIso (localizedClassifiedEdge g) :=
    isIso_localizedClassifiedEdge_right a h hcof
      (isFibrant_enrichedHom baseCofW catCofW catWeakW D) f
  let d := factorizationData (cofibrations (EnrichedCat.{w,u,w} V))
    (trivialFibrations (EnrichedCat.{w,u,w} V)) (walkingArrowToIsomorphism V)
  let : Cofibration d.i := (cofibration_iff _).2 d.hi
  let : WeakEquivalence d.p := (weakEquivalence_iff _).2 d.hp.2
  have hw : WeakEquivalence (pushout.inr d.i g) :=
    ((enrichedInvertibility_iff_derived catWeakV hProperV d.i d.p d.fac).1 hInvert) g
  have hc : trivialCofibrations _ (pushout.inr d.i g) :=
    (mem_trivialCofibrations_iff _).2 ⟨inferInstance, hw⟩
  have hL : trivialCofibrations (EnrichedCat.{w,u',w} W) (L.map (pushout.inr d.i g)) :=
    hQ.map_trivialCofibration _ hc
  let σ := walkingArrowIntoChangeBase (F := F)
  let : IsIso σ := isIso_walkingArrowIntoChangeBase a
  let τ := walkingIsoIntoChangeBase (F := F)
  let k := σ ≫ L.map d.i
  let e := L.map d.p ≫ inv τ
  have he : k ≫ e = walkingArrowToIsomorphism W := by
    dsimp only [k, e]
    rw [Category.assoc, ← L.map_comp_assoc, d.fac, ← Category.assoc, ← walkingObjects_square]
    simp [τ]
  let : WeakEquivalence (L.map d.p) := (weakEquivalence_iff _).2
    (catWeakW.symm ▸ changeBase_enrichedWeakEquivalence h hcof
      (catWeakV ▸ mem_weakEquivalences d.p))
  let : WeakEquivalence e := by dsimp [e, τ]; infer_instance
  have s₀ : IsPushout k (σ ≫ L.map g) (L.map (pushout.inl d.i g)) (L.map (pushout.inr d.i g)) :=
    (L.map_isPushout (IsPushout.of_hasPushout d.i g)).of_iso' (asIso σ)
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [k, σ]) (by simp) (by simp) (by simp)
  have s₁ : IsPushout k ((σ ≫ L.map g) ≫ A.counit.app D) (pushout.inl k f) (pushout.inr k f) := by
    rw [Category.assoc, walkingArrow_counit a f]
    exact IsPushout.of_hasPushout k f
  have sq := s₁.flip.of_left' s₀.flip
  let : WeakEquivalence (pushout.inr k f) := ((mem_trivialCofibrations_iff _).1
    ((trivialCofibrations _).of_isPushout sq hL)).2
  let : WeakEquivalence (strictInversionComparison k e he f) :=
    weakEquivalence_strictInversionComparison hProperW k e he f
  rw [← inr_strictInversionComparison k e he f]
  infer_instance

include baseCofV baseCofW catCofV catCofW catWeakV catWeakW h hcof hProperV hProperW in
/-- HTT Lemma A.3.2.20. A monoidal left Quillen functor transfers the original
invertibility hypothesis to the target model. -/
theorem enrichedInvertibility_of_changeBase
    (hInvert : EnrichedInvertibility (V := V)) :
    EnrichedInvertibility (V := W) := by
  apply (enrichedInvertibility_iff_fibrant catWeakW hProperW).2
  intro D _ f _ _
  exact weakEquivalence_inversion_of_changeBase_fibrant a baseCofV baseCofW
    catCofV catCofW catWeakV catWeakW h hcof hProperV hProperW hInvert f

end Transfer

end

end HigherToposTheory.EnrichedModel
