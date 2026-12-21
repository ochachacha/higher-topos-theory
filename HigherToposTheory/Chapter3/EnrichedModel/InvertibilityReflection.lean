module

public import HigherToposTheory.Chapter3.EnrichedModel.ChangeOfBaseQuillen
public import HigherToposTheory.Chapter3.EnrichedModel.DerivedInversion

/-!
# Reflection of enriched invertibility

[HTT Remark A.3.2.21](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=882),
April 2017, printed p. 864. A monoidal left Quillen equivalence reflects
the strict invertibility hypothesis for the enriched model categories of A.3.2.4
with their specified cofibrations and weak equivalences.

The comparison uses explicit all-object cofibrancy of the source base and
monoidal weak equivalences on both bases. Constructing both model structures
by A.3.2.4 requires all-object cofibrancy of each base as a separate input.
The printed (A1)–(A4) alone do not imply it
([Hub #3253](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3253)).

A.3.2.23 uses this converse with the flat-marking monoidal left Quillen
equivalence from the Joyal model structure to the Cartesian model structure
on marked simplicial sets.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open Functor.LaxMonoidal

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w u u'

attribute [local instance] enrichedCategory
set_option backward.isDefEq.respectTransparency false

open WalkingArrow (Obj)

variable {V : Type u} {W : Type u'} [Category.{w} V] [Category.{w} W]
  [MonoidalCategory V] [MonoidalCategory W]
  {F : V ⥤ W} {G : W ⥤ V} [F.Monoidal] {a : F ⊣ G}

section WalkingObjects

variable [HasInitial V] [HasInitial W]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [∀ X : W, PreservesColimit (Functor.empty.{0} W) (tensorLeft X)]
  [∀ X : W, PreservesColimit (Functor.empty.{0} W) (tensorRight X)]

-- The walking-object comparisons use the argument coordinated with Hub #3357.

/-- The canonical comparison on the labeled walking arrow. -/
def walkingArrowChangeBaseHom :
    walkingArrow.{w,w,u'} (𝟙_ W) ⟶ (changeBase F).obj (walkingArrow.{w,w,u} (𝟙_ V)) :=
  WalkingArrow.desc (𝟙_ W) (show walkingArrow (𝟙_ V) from Obj.source)
    (show walkingArrow (𝟙_ V) from Obj.target) (ε F)

theorem isIso_walkingArrowChangeBaseHom (a : F ⊣ G) :
    IsIso (walkingArrowChangeBaseHom (F := F)) := by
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

/-- The canonical comparison on the labeled walking isomorphism. -/
def walkingIsomorphismChangeBaseHom :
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

omit [HasInitial V] [HasInitial W]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [∀ X : W, PreservesColimit (Functor.empty.{0} W) (tensorLeft X)]
  [∀ X : W, PreservesColimit (Functor.empty.{0} W) (tensorRight X)] in
instance : IsIso (walkingIsomorphismChangeBaseHom (F := F)) := by
  apply isIso_of_bijective_of_hom_isIso
  · constructor
    · rintro (_ | _) (_ | _) h <;> first | rfl | cases h
    · rintro (_ | _)
      · exact ⟨WalkingIsomorphismObject.source, rfl⟩
      · exact ⟨WalkingIsomorphismObject.target, rfl⟩
  · intro x y
    change IsIso (ε F)
    infer_instance

/-- The walking-object comparisons identify the original arrow-to-isomorphism map. -/
theorem walkingArrowToIsomorphism_changeBase :
    walkingArrowToIsomorphism W ≫ walkingIsomorphismChangeBaseHom (F := F) =
      walkingArrowChangeBaseHom ≫ (changeBase F).map (walkingArrowToIsomorphism V) := by
  refine WalkingArrow.ext (𝟙_ W) (F := _) (G := _) rfl rfl ?_
  change (𝟙 _ ≫ ε F) ≫ 𝟙 _ = ε F ≫ F.map (𝟙 (𝟙_ V))
  rw [F.map_id, Category.id_comp, Category.comp_id]

/-- The original classifier transported by the supplied monoidal functor. -/
def changeBaseClassifyingArrow {C : EnrichedCat.{w,u,w} V}
    (f : walkingArrow (𝟙_ V) ⟶ C) :
    walkingArrow (𝟙_ W) ⟶ (changeBase F).obj C :=
  walkingArrowChangeBaseHom ≫ (changeBase F).map f

variable [ModelCategory V] [ModelCategory W]
  [(weakEquivalences V).IsMonoidal] [(weakEquivalences W).IsMonoidal]
  (h : IsQuillenAdjunction a) (hcof : ∀ X : V, IsCofibrant X)

/-- Localization of the transported classifier is the image of the original localized edge. -/
theorem localizedClassifiedEdge_changeBase {C : EnrichedCat.{w,u,w} V}
    (f : walkingArrow (𝟙_ V) ⟶ C) :
    (homotopyChangeBase h hcof C).map (localizedClassifiedEdge f) =
      localizedClassifiedEdge (changeBaseClassifyingArrow (F := F) f) := by
  let K := localizedChangeBase h hcof
  let ev := (localizedChangeBaseIso h hcof).hom
  let QV := homotopyBase V
  let QW := homotopyBase W
  let g : 𝟙_ V ⟶ f.obj Obj.source ⟶[V] f.obj Obj.target := f.map Obj.source Obj.target
  let x : TransportEnrichment QW (TransportEnrichment F C) := f.obj Obj.source
  let y : TransportEnrichment QW (TransportEnrichment F C) := f.obj Obj.target
  change ForgetEnrichment.homOf (localizedBase W) (X := x) (Y := y)
      (((ε K ≫ K.map (ε QV ≫ QV.map g)) ≫ ev.app _) ≫ 𝟙 _) =
    ForgetEnrichment.homOf (localizedBase W) (X := x) (Y := y) (ε QW ≫ QW.map (ε F ≫ F.map g))
  congr 1
  have hn := ev.naturality g
  change K.map (QV.map g) ≫ ev.app _ = ev.app _ ≫ QW.map (F.map g) at hn
  have hu := NatTrans.IsMonoidal.unit (τ := ev)
  change (ε K ≫ K.map (ε QV)) ≫ ev.app (𝟙_ V) = ε QW ≫ QW.map (ε F) at hu
  simp only [K.map_comp, QW.map_comp, Category.comp_id, Category.assoc, hn]
  simp only [← Category.assoc, hu]

end WalkingObjects

section Pushout

variable [HasInitial V] [HasInitial W]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [∀ X : W, PreservesColimit (Functor.empty.{0} W) (tensorLeft X)]
  [∀ X : W, PreservesColimit (Functor.empty.{0} W) (tensorRight X)]
  [HasPushouts (EnrichedCat.{w,u,w} V)]

/-- The image of the original inversion square, with its two incoming walking objects
identified with their original counterparts over the target base. -/
theorem isPushout_changeBaseInversion (a : F ⊣ G) {C : EnrichedCat.{w,u,w} V}
    (f : walkingArrow (𝟙_ V) ⟶ C) :
    IsPushout (walkingArrowToIsomorphism W) (changeBaseClassifyingArrow (F := F) f)
      (walkingIsomorphismChangeBaseHom ≫ (changeBase F).map (pushout.inl (walkingArrowToIsomorphism V) f))
      ((changeBase F).map (pushout.inr (walkingArrowToIsomorphism V) f)) := by
  let L := changeBase.{w,u,u',w} F
  let : L.IsLeftAdjoint := ⟨_, ⟨changeBaseAdjunction a⟩⟩
  let : IsIso (walkingArrowChangeBaseHom (F := F)) := isIso_walkingArrowChangeBaseHom a
  exact (L.map_isPushout (IsPushout.of_hasPushout (walkingArrowToIsomorphism V) f)).of_iso'
    (asIso walkingArrowChangeBaseHom) (asIso walkingIsomorphismChangeBaseHom)
    (Iso.refl _) (Iso.refl _) (walkingArrowToIsomorphism_changeBase (F := F)).symm
    (by simp [changeBaseClassifyingArrow, L]) (by simp [L]) (by simp [L])

end Pushout

section Reflection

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

include baseCofV baseCofW catCofV catCofW catWeakV catWeakW h hcof in
/-- HTT A.3.2.21 in the explicit all-cofibrant setting of A.3.2.4.
Given the two enriched model structures with their specified classes, this
comparison takes all objects of the source base to be cofibrant (`hcof`) and
takes monoidal weak equivalences on both bases. The criterion `he` is for the
supplied base Quillen adjunction.

The actual enriched left Quillen functor carries the cofibrational classifier
and its localized edge to the target. The walking comparisons identify both
legs of the image of the strict inversion pushout. The localized base
equivalence reflects both the Homwise and the essential-surjectivity conditions
for the weak equivalence of the original inclusion. -/
theorem enrichedInvertibility_reflects_changeBase (he : h.WeakEquivalenceCriterion)
    (hInvert : EnrichedInvertibility (V := W)) :
    EnrichedInvertibility (V := V) := by
  intro C f _ hf
  let L := changeBase.{w,u,u',w} F
  let g := changeBaseClassifyingArrow (F := F) f
  let hQ := changeBase_isQuillenAdjunction baseCofV baseCofW catCofV catCofW
    catWeakV catWeakW h hcof
  let : IsIso (walkingArrowChangeBaseHom (F := F)) := isIso_walkingArrowChangeBaseHom a
  let : Cofibration (L.map f) := (cofibration_iff _).2 (hQ.map_cofibration _ (mem_cofibrations f))
  let : Cofibration g := by dsimp only [g, changeBaseClassifyingArrow]; infer_instance
  let : IsIso (localizedClassifiedEdge g) := by
    rw [← localizedClassifiedEdge_changeBase h hcof f]
    exact (homotopyChangeBase h hcof C).map_isIso _
  let s := isPushout_changeBaseInversion a f
  let : WeakEquivalence (pushout.inr (walkingArrowToIsomorphism W) g) := hInvert g
  have hw : WeakEquivalence (L.map (pushout.inr (walkingArrowToIsomorphism V) f)) := by
    rw [← s.inr_isoPushout_inv]
    infer_instance
  apply (weakEquivalence_iff _).2
  rw [catWeakV]
  apply enrichedWeakEquivalence_of_changeBase h hcof he
  exact catWeakW ▸ (weakEquivalence_iff _).1 hw

end Reflection

end

end HigherToposTheory.EnrichedModel
