module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedObjectLabelRectification
public import HigherToposTheory.Chapter3.EnrichedModel.StrictEquivalenceLifts
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedEndpointHomotopy
public import HigherToposTheory.Chapter1.SmallObjectPreservation

/-!
# Fibrant enriched categories and local fibrations

[HTT Theorem A.3.2.24](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=883),
April 2017, printed pp. 865–868. The proof works in the original A.3.2.4 model
with the all-cofibrant monoidal input. The final fixed-object lifting step
uses a Hom-only factorization in place of the mapping-space assertion in
Lemma A.3.2.26.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MonoidalCategory MorphismProperty
open HigherToposTheory.EnrichedModel.ObjectFirst

namespace HigherToposTheory.EnrichedModel

section StrongLocalization

noncomputable section

universe w u

attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [ModelCategory V]
  [(weakEquivalences V).IsMonoidal]

/-- The homotopy category for the strong change of enrichment used by the original model. -/
abbrev strongHomotopyCategory (C : EnrichedCat.{w,u,w} V) :=
  ForgetEnrichment (localizedBase V) (TransportEnrichment (homotopyBase V) C)

/-- The object in the strong localization corresponding to an original enriched object. -/
abbrev strongHomotopyObject {C : EnrichedCat.{w,u,w} V} (x : C) :
    strongHomotopyCategory C :=
  ForgetEnrichment.of (localizedBase V) (C := TransportEnrichment (homotopyBase V) C) x

/-- The strong-localization class of the given point of the original Hom. -/
abbrev strongHomotopyArrow {C : EnrichedCat.{w,u,w} V} {x y : C}
    (f : 𝟙_ V ⟶ (x ⟶[V] y)) : strongHomotopyObject x ⟶ strongHomotopyObject y :=
  ForgetEnrichment.homOf (localizedBase V)
    (Functor.LaxMonoidal.ε (homotopyBase V) ≫ (homotopyBase V).map f)

/-- Invertibility of the original point in the strong change of enrichment. -/
abbrev IsStrongEnrichedEquivalence {C : EnrichedCat.{w,u,w} V} {x y : C}
    (f : 𝟙_ V ⟶ (x ⟶[V] y)) : Prop :=
  IsIso (strongHomotopyArrow f)

variable [MonoidalModelPushoutProduct V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

variable {C D : EnrichedCat.{w,u,w} V}

/-- The fixed-endpoint comparison in the strong localization of the original model. -/
theorem lifts_strongHomotopyIso_iff (allCofibrant : ∀ X : V, IsCofibrant X) (F : C ⟶ D) (hF : HasHomFibrations F)
    (hD : IsLocallyFibrant (V := V) D) {x y' : C} {y : D}
    (h : F.obj y' = y) (f : 𝟙_ V ⟶ (F.obj x ⟶[V] y)) :
    (∃ e : strongHomotopyObject x ≅ strongHomotopyObject y',
      (forgetHo F).map e.hom ≫ eqToHom (congrArg strongHomotopyObject h) = strongHomotopyArrow f) ↔
    ∃ g : 𝟙_ V ⟶ (x ⟶[V] y'), IsStrongEnrichedEquivalence g ∧
      g ≫ FilteredEnrichedColimits.mapHom F rfl h = f := by
  let : IsCofibrant (𝟙_ V) := allCofibrant _
  let S := homotopyCategoryToStrong (C := C) allCofibrant
  let T := homotopyCategoryToStrong (C := D) allCofibrant
  have mapEq (a : homotopyObject (V := V) x ⟶ homotopyObject (V := V) y') :
      T.map ((homotopyFunctor F).map a ≫ eqToHom (congrArg (homotopyObject (V := V) (C := D)) h)) =
        (forgetHo F).map (S.map a) ≫ eqToHom (congrArg strongHomotopyObject h) := by
    subst y
    simp only [eqToHom_refl, Category.comp_id]
    exact (Category.comp_id _).symm
  have arrowEq : T.map (homotopyArrow (C := D) f) = strongHomotopyArrow f :=
    homotopyCategoryToStrong_map_arrow allCofibrant f
  have homEq : mapHomToEndpoint F (x := x) h = FilteredEnrichedColimits.mapHom F rfl h := by
    subst y
    rw [mapHomToEndpoint_rfl, FilteredEnrichedColimits.mapHom_rfl]
  constructor
  · rintro ⟨e, he⟩
    let i := S.preimageIso e
    have hi : S.map i.hom = e.hom := S.map_preimage _
    have hLift := T.map_injective ((mapEq i.hom).trans (by rw [hi, he, arrowEq]))
    obtain ⟨g, hg, hgf⟩ := (lifts_homotopyIso_iff F hF hD h f).1 ⟨i, hLift⟩
    let : IsIso (homotopyArrow g) := hg
    have hg' : IsIso (S.map (homotopyArrow g)) := inferInstance
    have hMap : S.map (homotopyArrow g) = strongHomotopyArrow g :=
      homotopyCategoryToStrong_map_arrow allCofibrant g
    have hgStrong : IsIso (strongHomotopyArrow g) := hMap ▸ hg'
    exact ⟨g, hgStrong, homEq ▸ hgf⟩
  · rintro ⟨g, hg, hgf⟩
    have hg' : IsEnrichedEquivalence g := by
      have : IsIso (S.map (homotopyArrow g)) :=
        (homotopyCategoryToStrong_map_arrow allCofibrant g).symm ▸ hg
      exact isIso_of_reflects_iso _ S
    obtain ⟨i, hi⟩ := (lifts_homotopyIso_iff F hF hD h f).2 ⟨g, hg', homEq.symm ▸ hgf⟩
    exact ⟨S.mapIso i, (mapEq i.hom).symm.trans ((congrArg T.map hi).trans arrowEq)⟩

/-- In the original strong localization, isomorphism lifting agrees with lifting the strict
points of the original Homs. -/
theorem strongHomotopyIsofibration_iff_equivalenceLifting
    (allCofibrant : ∀ X : V, IsCofibrant X) (F : C ⟶ D) (hF : HasHomFibrations F)
    (hD : IsLocallyFibrant (V := V) D) :
    (∀ (x : strongHomotopyCategory C) (y : strongHomotopyCategory D) (e : (forgetHo F).obj x ≅ y),
      ∃ (y' : strongHomotopyCategory C) (h : (forgetHo F).obj y' = y) (g : x ≅ y'),
        (forgetHo F).map g.hom ≫ eqToHom h = e.hom) ↔
    ∀ (x : C) (y : D) (f : 𝟙_ V ⟶ (F.obj x ⟶[V] y)), IsStrongEnrichedEquivalence f →
      ∃ (y' : C) (h : F.obj y' = y) (g : 𝟙_ V ⟶ (x ⟶[V] y')),
        IsStrongEnrichedEquivalence g ∧ g ≫ FilteredEnrichedColimits.mapHom F rfl h = f := by
  let : IsCofibrant (𝟙_ V) := allCofibrant _
  constructor
  · intro hl x y f hf
    let i := @asIso _ _ _ _ (strongHomotopyArrow f) hf
    obtain ⟨z, hz, e, he⟩ := hl (strongHomotopyObject x) (strongHomotopyObject y) i
    have h : F.obj z = y := hz
    obtain ⟨g, hg, heq⟩ := (lifts_strongHomotopyIso_iff allCofibrant F hF hD h f).1 ⟨e, he⟩
    exact ⟨z, h, g, hg, heq⟩
  · intro hl x y e
    let T := homotopyCategoryToStrong (C := D) allCofibrant
    let i := T.preimageIso (X := homotopyObject (V := V) (F.obj x))
      (Y := homotopyObject (V := V) (C := D) y) e
    obtain ⟨f, hf, hClass⟩ := represents_homotopyIso hD i
    have he : strongHomotopyArrow f = e.hom :=
      (homotopyCategoryToStrong_map_arrow allCofibrant f).symm.trans
        ((congrArg T.map hClass).trans (T.map_preimage _))
    let : IsIso (strongHomotopyArrow f) := he.symm ▸ (inferInstance : IsIso e.hom)
    obtain ⟨z, hz, g, hg, heq⟩ := hl x y f inferInstance
    obtain ⟨l, hLift⟩ := (lifts_strongHomotopyIso_iff allCofibrant F hF hD hz f).2 ⟨g, hg, heq⟩
    exact ⟨z, hz, l, hLift.trans he⟩

end

end StrongLocalization

noncomputable section

universe w u

attribute [local instance] enrichedCategory
set_option backward.isDefEq.respectTransparency false

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [ModelCategory V] [ModelCategory (EnrichedCat.{w,u,w} V)]
  [IsLocallyPresentable.{w} (EnrichedCat.{w,u,w} V)]

section FixedLabels

variable {I J : Type w} {S T : I → V} {K L : J → V}
  (g : ∀ t, S t ⟶ T t) (j : ∀ t, K t ⟶ L t)
  (hE : cofibrations (EnrichedCat.{w,u,w} V) = weakSaturation.{w} (mixedGenerators g))
  (hJ : (ofHoms j).rlp = fibrations V) (hV : weakSaturation.{w} (ofHoms g) = cofibrations V)

include hE hJ hV in
/-- A left factor using only the original walking trivial cofibrations gives
the required diagonal when the weak comparison is already surjective on the
specified object labels. Only the actual Hom maps are used in its right class. -/
theorem liftWithOriginalObjectLabels [(weakEquivalences V).IsMonoidal]
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
    (hWalk : homCells j ≤ trivialCofibrations (EnrichedCat.{w,u,w} V))
    {A B C C' D : EnrichedCat.{w,u,w} V} (k : A ⟶ B) [Cofibration k]
    (u : C ⟶ C') (p : C' ⟶ D) (hu : Function.Surjective u.obj)
    (huHom : ∀ x y : C, WeakEquivalence (u.map x y)) (hF : HasHomFibrations (u ≫ p))
    (a : A ⟶ C) (α : B ⟶ C') (hOld : k ≫ α = a ≫ u) :
    ∃ β : B ⟶ C, k ≫ β = a ∧ β ≫ (u ≫ p) = α ≫ p := by
  let Q := homCells j
  let : IsSmall.{w} Q := isSmall_ofHoms _
  obtain ⟨κ, hκ, hκsmall⟩ := ObjectProperty.le_isCardinalPresentable.{w}
    (ObjectProperty.ofObj (fun b : Q.toSet ↦ b.val.left))
  let d := smallObjectFactorization Q κ (fun b ↦ hκsmall _ ⟨b⟩)
  let i := d.i.app (Arrow.mk u)
  let q := d.p.app (Arrow.mk u)
  have hfac : i ≫ q = u := d.fac_app
  have hi : Q.rlp.llp i := weakSaturation_le (le_llp_rlp Q) _ (d.hi (Arrow.mk u))
  have hiObj : Function.Bijective i.obj := homCells_left_obj_bijective i j hi
  have hiT : trivialCofibrations (EnrichedCat.{w,u,w} V) i := by
    have h := (antitone_llp (antitone_rlp hWalk) _) hi
    rwa [trivialCofibrations_rlp, fibrations_llp] at h
  have hiW : enrichedWeakEquivalences V i := by
    rw [← hW]
    exact (weakEquivalence_iff _).1 ((mem_trivialCofibrations_iff _).1 hiT).2
  have hq : Q.rlp q := d.hp (Arrow.mk u)
  have hqHom (x y : d.Z.obj (Arrow.mk u)) : (ofHoms g).rlp (q.map x y) := by
    obtain ⟨a',rfl⟩ := hiObj.2 x
    obtain ⟨b',rfl⟩ := hiObj.2 y
    let : WeakEquivalence (i.map a' b') := hiW.1 a' b'
    let : WeakEquivalence (i.map a' b' ≫ q.map (i.obj a') (i.obj b')) := by
      change WeakEquivalence ((i ≫ q).map a' b')
      rw [hfac]
      exact huHom a' b'
    have hWq := weakEquivalence_of_precomp (i.map a' b') (q.map (i.obj a') (i.obj b'))
    have hFq := (homCells_rlp j q).1 hq (i.obj a') (i.obj b')
    rw [hJ] at hFq
    rw [← rlp_weakSaturation.{w}, hV, cofibrations_rlp]
    exact (mem_trivialFibrations_iff _).2 ⟨(fibration_iff _).2 hFq, hWq⟩
  have hqSurj : Function.Surjective q.obj := by
    intro y
    obtain ⟨x, hx⟩ := hu y
    exact ⟨i.obj x, (congrArg (fun F : C ⟶ C' ↦ F.obj x) hfac).trans hx⟩
  have hqT := (mixedGenerators_rlp g q).2 ⟨hqSurj, hqHom⟩
  rw [← rlp_weakSaturation.{w}, ← hE, cofibrations_rlp] at hqT
  let sq : CommSq (a ≫ i) k q α := ⟨by rw [Category.assoc,hfac, hOld]⟩
  have hk : (trivialFibrations (EnrichedCat.{w,u,w} V)).llp k := by
    rw [trivialFibrations_llp]
    exact (cofibration_iff _).1 inferInstance
  obtain ⟨l⟩ := ((hk q hqT).sq_hasLift sq).exists_lift
  have hFp : Q.rlp (u ≫ p) := (homCells_rlp j (u ≫ p)).2 fun x y ↦ by
    rw [hJ]
    exact (fibration_iff _).1 (hF x y)
  let sq' : CommSq (𝟙 C) i (u ≫ p) (q ≫ p) := ⟨by rw [Category.id_comp, ←Category.assoc, hfac]⟩
  obtain ⟨r⟩ := ((hi _ hFp).sq_hasLift sq').exists_lift
  refine ⟨l.l ≫ r.l, ?_, ?_⟩
  · rw [← Category.assoc, l.fac_left, Category.assoc, r.fac_left, Category.comp_id]
  · rw [Category.assoc, r.fac_right, ← Category.assoc, l.fac_right]

include hE hJ hV in
/-- The fixed-label lifting argument reuses the chosen object labels and the
original Hom maps of all three categories. -/
private theorem liftAfterObjectRectification [(weakEquivalences V).IsMonoidal]
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
    (hWalk : homCells j ≤ trivialCofibrations (EnrichedCat.{w,u,w} V))
    {A B C C' D : EnrichedCat.{w,u,w} V} (k : A ⟶ B) [Cofibration k]
    (u : C ⟶ C') (p : C' ⟶ D) (huHom : ∀ x y : C, WeakEquivalence (u.map x y))
    (hF : HasHomFibrations (u ≫ p)) (a : A ⟶ C) (α : B ⟶ C') (hOld : k ≫ α = a ≫ u)
    (s : B → C) (ha : ∀ x : A, s (k.obj x) = a.obj x) (hα : ∀ b : B, u.obj (s b) = α.obj b) :
    ∃ β : B ⟶ C, k ≫ β = a ∧ β ≫ (u ≫ p) = α ≫ p := by
  let a' := intoLabels s a k.obj (funext fun x ↦ (ha x).symm)
  let α' := intoLabels (u.obj ∘ s) α id (funext fun b ↦ (hα b).symm)
  let U := onLabelMap s u
  let P := onLabelMap (u.obj ∘ s) p
  have hOld' : a' ≫ U = k ≫ α' := by
    apply labels_ext (u.obj ∘ s) (f := a' ≫ U) (g := k ≫ α') (fun _ ↦ rfl)
    rw [Category.assoc, onLabelMap_forget, ← Category.assoc a', intoLabels_forget, ← hOld,
      Category.assoc, intoLabels_forget]
  obtain ⟨β, hβα, hβP⟩ := liftWithOriginalObjectLabels g j hE hJ hV hW hWalk k U P
    (Function.surjective_id) (fun x y ↦ huHom (s x) (s y)) (fun x y ↦ hF (s x) (s y))
    a' α' hOld'.symm
  refine ⟨β ≫ reindexComparison s, ?_, ?_⟩
  · rw [← Category.assoc, hβα, intoLabels_forget]
  · calc
      (β ≫ reindexComparison s) ≫ u ≫ p =
          (β ≫ U ≫ P) ≫ reindexComparison (p.obj ∘ (u.obj ∘ s)) := by
            simp only [Category.assoc, U, P, onLabelMap_forget, onLabelMap_forget_assoc]
      _ = α' ≫ P ≫ reindexComparison (p.obj ∘ (u.obj ∘ s)) := by rw [hβP, Category.assoc]
      _ = α ≫ p := by
        dsimp only [P]
        rw [onLabelMap_forget, ← Category.assoc, intoLabels_forget]

end FixedLabels

end

end HigherToposTheory.EnrichedModel

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
  HomotopicalAlgebra MonoidalCategory MorphismProperty

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w u

attribute [local instance] enrichedCategory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WalkingArrow (Obj)
open FilteredEnrichedColimits (mapHom mapHom_comp mapHom_rfl)

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ K : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft K)]
  [∀ K : V, PreservesColimit (Functor.empty.{0} V) (tensorRight K)]
  [ModelCategory V] [(weakEquivalences V).IsMonoidal]
  [ModelCategory (Enr (V := V))]

variable {I : Type w} {S T : I → V} {g : ∀ t, S t ⟶ T t}

/-- Each original Hom of the walking map is the base map or an isomorphism. -/
private theorem walkingArrowMap_weakEquivalence_forward
    (hE : weakEquivalences (Enr (V := V)) = enrichedWeakEquivalences V)
    {K L : V} (i : K ⟶ L) (hi : weakEquivalences V i) :
    weakEquivalences (Enr (V := V)) (walkingArrowMap i) := by
  rw [hE]
  apply enrichedWeakEquivalences_of_surjective V (walkingArrowMap i)
  · rintro (_ | _)
    · exact ⟨Obj.source, rfl⟩
    · exact ⟨Obj.target, rfl⟩
  · rintro (_ | _) (_ | _)
    · exact (weakEquivalence_iff _).2 ((weakEquivalences V).id_mem (𝟙_ V))
    · exact (weakEquivalence_iff _).2 hi
    · change WeakEquivalence (initial.to (⊥_ V))
      rw [initialIsInitial.hom_ext (initial.to _) (𝟙 _)]
      infer_instance
    · exact (weakEquivalence_iff _).2 ((weakEquivalences V).id_mem (𝟙_ V))

/-- A walking map of a trivial cofibration is an actual enriched trivial cofibration. -/
private theorem walkingArrowMap_isTrivialCofibration
    (hV : weakSaturation.{w} (ofHoms g) = cofibrations V)
    (hE : cofibrations (Enr (V := V)) = weakSaturation.{w} (ObjectFirst.mixedGenerators g))
    (hW : weakEquivalences (Enr (V := V)) = enrichedWeakEquivalences V)
    {K L : V} (i : K ⟶ L) (hi : trivialCofibrations V i) :
    trivialCofibrations (Enr (V := V)) (walkingArrowMap.{w,w,u} i) := by
  have hi' := (mem_trivialCofibrations_iff i).mp hi
  refine (mem_trivialCofibrations_iff _).2 ⟨?_, (weakEquivalence_iff _).2
    (walkingArrowMap_weakEquivalence_forward hW i ((weakEquivalence_iff i).1 hi'.2))⟩
  rw [cofibration_iff, ← trivialFibrations_llp]
  intro B B' p hp
  apply walkingArrow_lifting_of_hom_lifting i p
  have hp' : (ObjectFirst.mixedGenerators g).rlp p := by
    rw [← rlp_weakSaturation.{w}, ← hE, cofibrations_rlp]
    exact hp
  have hHom := ((ObjectFirst.mixedGenerators_rlp g p).1 hp').2
  intro a b
  have hab := hHom a b
  rw [← rlp_weakSaturation.{w}, hV] at hab
  exact hab i ((cofibration_iff i).1 hi'.1)

/-- In the original enriched model, a fibration induces fibrations on the actual Hom maps. -/
theorem hasHomFibrations_of_fibration
    (hV : weakSaturation.{w} (ofHoms g) = cofibrations V)
    (hE : cofibrations (Enr (V := V)) = weakSaturation.{w} (ObjectFirst.mixedGenerators g))
    (hW : weakEquivalences (Enr (V := V)) = enrichedWeakEquivalences V)
    {C D : Enr (V := V)} (F : C ⟶ D) [Fibration F] : HasHomFibrations F := by
  intro x y
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro K L i hi
  have hwalk := (mem_trivialCofibrations_iff _).1 (walkingArrowMap_isTrivialCofibration hV hE hW i hi)
  let : Cofibration (walkingArrowMap.{w,w,u} i) := hwalk.1
  let : WeakEquivalence (walkingArrowMap.{w,w,u} i) := hwalk.2
  exact lifts_on_hom_of_lifts_walkingArrow F i inferInstance x y

omit [ModelCategory V] [(weakEquivalences V).IsMonoidal] in
private theorem isCofibrant_enrichedPoint
    (hE : cofibrations (Enr (V := V)) = weakSaturation.{w} (ObjectFirst.mixedGenerators g)) :
    IsCofibrant (point.{w,w,u} V) := by
  apply (isCofibrant_iff_of_isInitial (addObject V) (EnrichedCoproducts.emptyIsInitial V)).2
  rw [cofibration_iff, ← trivialFibrations_llp]
  intro B B' p hp
  have hp' : (ObjectFirst.mixedGenerators g).rlp p := by
    rw [← rlp_weakSaturation.{w}, ← hE, cofibrations_rlp]
    exact hp
  exact hp' (addObject V) ⟨none⟩

/-- Lift the entire classifier of an invertible edge, with its source fixed. -/
private theorem lift_invertible_classifier
    (hV : weakSaturation.{w} (ofHoms g) = cofibrations V)
    (hE : cofibrations (Enr (V := V)) = weakSaturation.{w} (ObjectFirst.mixedGenerators g))
    (hW : weakEquivalences (Enr (V := V)) = enrichedWeakEquivalences V)
    (hProper : IsLeftProper (Enr (V := V))) (hInv : EnrichedInvertibility (V := V))
    (hUnit : IsCofibrant (𝟙_ V))
    {C D : Enr (V := V)} (F : C ⟶ D) [Fibration F] [IsFibrant D]
    (x : C) (f : walkingArrow (𝟙_ V) ⟶ D) [IsIso (localizedClassifiedEdge f)]
    (hx : F.obj x = f.obj Obj.source) :
    ∃ l : walkingArrow (𝟙_ V) ⟶ C,
      l.obj Obj.source = x ∧ l ≫ F = f ∧ IsIso (localizedClassifiedEdge l) := by
  let replacement := MorphismProperty.factorizationData (cofibrations _) (trivialFibrations _)
    (walkingArrowToIsomorphism V)
  let : Cofibration replacement.i := (cofibration_iff _).2 replacement.hi
  let : WeakEquivalence replacement.p := (weakEquivalence_iff _).2 replacement.hp.2
  let Q := enrichedPointCylinder hW replacement.i replacement.p
  let : Q.IsGood := enrichedPointCylinder_isGood hV hE.symm hUnit hW replacement.i replacement.p
  let : IsCofibrant (point.{w,w,u} V) := isCofibrant_enrichedPoint hE
  obtain ⟨r, H, hr, hH⟩ :=
    enrichedEndpointHomotopy hW hProper hInv replacement.i replacement.p replacement.fac f
  have hClassifier : replacement.i ≫ H.h = f := by
    rw [hH, pushout.condition_assoc, hr, comp_id]
  have hSq : CommSq (selectObject V x) Q.i₀ F H.h := by
    constructor
    calc
      selectObject V x ≫ F = selectObject V Obj.source ≫ f := point_ext' hx
      _ = Q.i₀ ≫ H.h := by
        change _ = (selectObject V Obj.source ≫ replacement.i) ≫ H.h
        rw [assoc, hClassifier]
  obtain ⟨lift⟩ := (inferInstance : HasLiftingProperty Q.i₀ F).sq_hasLift hSq |>.exists_lift
  refine ⟨replacement.i ≫ lift.l, ?_, ?_, ?_⟩
  · exact congrArg (fun k : point V ⟶ C ↦ k.obj PUnit.unit) lift.fac_left
  · rw [assoc, lift.fac_right]
    exact hClassifier
  · have he : IsIso (localizedClassifiedEdge (replacement.i ≫ replacement.p)) := by
      rw [replacement.fac]
      exact isIso_localizedClassifiedEdge_walkingArrowToIsomorphism
    let : IsIso (localizedClassifiedEdge replacement.i) :=
      (isIso_localizedClassifiedEdge_iff_of_weakEquivalence hW replacement.i replacement.p).1 he
    rw [localizedClassifiedEdge_comp]
    infer_instance

/-- HTT A.3.2.10(ii′) for an actual enriched fibration with fibrant codomain. -/
theorem lifts_enrichedEquivalence_of_fibration
    (hV : weakSaturation.{w} (ofHoms g) = cofibrations V)
    (hE : cofibrations (Enr (V := V)) = weakSaturation.{w} (ObjectFirst.mixedGenerators g))
    (hW : weakEquivalences (Enr (V := V)) = enrichedWeakEquivalences V)
    (hProper : IsLeftProper (Enr (V := V))) (hInv : EnrichedInvertibility (V := V))
    (allCofibrant : ∀ K : V, IsCofibrant K)
    {C D : Enr (V := V)} (F : C ⟶ D) [Fibration F] [IsFibrant D]
    (x : C) (y : D) (f : 𝟙_ V ⟶ (F.obj x ⟶[V] y)) (hf : IsStrongEnrichedEquivalence f) :
    ∃ (y' : C) (h : F.obj y' = y) (f' : 𝟙_ V ⟶ (x ⟶[V] y')),
      IsStrongEnrichedEquivalence f' ∧ f' ≫ mapHom F rfl h = f := by
  let classifier : walkingArrow (𝟙_ V) ⟶ D := WalkingArrow.desc (𝟙_ V) (F.obj x) y f
  let : IsIso (localizedClassifiedEdge classifier) := hf
  obtain ⟨l, hx, hl, hlIso⟩ :=
    lift_invertible_classifier hV hE hW hProper hInv (allCofibrant (𝟙_ V)) F x classifier rfl
  subst x
  have hy : F.obj (l.obj Obj.target) = y :=
    congrArg (fun k : walkingArrow (𝟙_ V) ⟶ D ↦ k.obj Obj.target) hl
  refine ⟨l.obj Obj.target, hy, l.map Obj.source Obj.target, hlIso, ?_⟩
  calc
    _ = classifier.map Obj.source Obj.target := by
      simpa only [mapHom_rfl] using
        mapHom_comp hl (a := Obj.source) (b := Obj.target) rfl rfl rfl hy rfl rfl
    _ = f := rfl

end
end HigherToposTheory.EnrichedModel

open CategoryTheory MonoidalCategory HomotopicalAlgebra

namespace HigherToposTheory.EnrichedModel

/-- Lift the image of an isomorphism along the composite and compose with the
inverse of that lift. The resulting isomorphism is over the transported identity. -/
theorem normalizeIsoOverBase
    {C E D : Type*} [Category* C] [Category* E] [Category* D]
    (u : C ⥤ E) (p : E ⥤ D)
    (hlift : ∀ (x : C) (y : D) (e : (u ⋙ p).obj x ≅ y),
      ∃ (x' : C) (h : (u ⋙ p).obj x' = y) (g : x ≅ x'),
        (u ⋙ p).map g.hom ≫ eqToHom h = e.hom)
    {x : C} {z : E} (e : u.obj x ≅ z) :
    ∃ (x' : C) (e' : u.obj x' ≅ z) (h : p.obj z = p.obj (u.obj x')),
      p.map e'.hom ≫ eqToHom h = 𝟙 (p.obj (u.obj x')) := by
  obtain ⟨x', h, g, hg⟩ := hlift x (p.obj z) (p.mapIso e)
  refine ⟨x', (u.mapIso g).symm ≪≫ e, h.symm, ?_⟩
  change p.map (u.map g.inv ≫ e.hom) ≫ eqToHom h.symm = _
  rw [p.map_comp, Category.assoc]
  change (u ⋙ p).map g.inv ≫ p.map e.hom ≫ eqToHom h.symm = _
  change (u ⋙ p).map g.hom ≫ eqToHom h = p.map e.hom at hg
  rw [← hg, Category.assoc, eqToHom_trans h h.symm, eqToHom_refl, Category.comp_id,
    ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id]
  exact (u ⋙ p).map_id x'

attribute [local instance] enrichedCategory

universe w u

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [ModelCategory V]
  [(weakEquivalences V).IsMonoidal]

/-- The induced functor on the original localized enrichment preserves composition strictly. -/
theorem forgetHo_comp {C E D : EnrichedCat.{w,u,w} V} (u : C ⟶ E) (p : E ⟶ D) :
    forgetHo (u ≫ p) = forgetHo u ⋙ forgetHo p := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro X Y f
  have hmap : (forgetHo (u ≫ p)).map f = (forgetHo u ⋙ forgetHo p).map f := by
    let Q := homotopyBase V
    let x : C := X
    let y : C := Y
    let a : 𝟙_ _ ⟶ Q.obj (x ⟶[V] y) := f
    change a ≫ Q.map (u.map x y ≫ p.map (u.obj x) (u.obj y)) =
      (a ≫ Q.map (u.map x y)) ≫ Q.map (p.map (u.obj x) (u.obj y))
    rw [Q.map_comp, Category.assoc]
  exact hmap.trans ((Category.id_comp _).trans (Category.comp_id _)).symm

end HigherToposTheory.EnrichedModel

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomotopicalAlgebra

namespace HigherToposTheory.EnrichedModel

universe o w u

attribute [local instance] enrichedCategory

noncomputable section

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]

/-- One-object enrichment whose Hom is a specified terminal object of the base. -/
@[instance_reducible] def terminalEnrichment {T : V} (hT : IsTerminal T) :
    EnrichedCategory V PUnit.{o + 1} where
  Hom _ _ := T
  id _ := hT.from _
  comp _ _ _ := hT.from _
  id_comp _ _ := hT.hom_ext _ _
  comp_id _ _ := hT.hom_ext _ _
  assoc _ _ _ _ := hT.hom_ext _ _

/-- The bundled terminal enriched category. -/
def terminalEnrichedCat {T : V} (hT : IsTerminal T) : EnrichedCat.{w,u,o} V :=
  @EnrichedCat.of V _ _ PUnit.{o + 1} (terminalEnrichment hT)

/-- Collapse objects to the unique point and each Hom by the terminal map. -/
def terminalCollapse {T : V} (hT : IsTerminal T) (C : EnrichedCat.{w,u,o} V) :
    C ⟶ terminalEnrichedCat hT where
  obj _ := PUnit.unit
  map x y := hT.from (x ⟶[V] y)
  map_id _ := hT.hom_ext _ _
  map_comp _ _ _ := hT.hom_ext _ _

def terminalEnrichedCat_isTerminal {T : V} (hT : IsTerminal T) :
    IsTerminal (terminalEnrichedCat hT : EnrichedCat.{w,u,o} V) := by
  refine IsTerminal.ofUniqueHom (terminalCollapse hT) fun C F ↦ ?_
  refine EnrichedFunctor.ext V (fun x ↦ ?_) (fun x y ↦ ?_)
  · exact Subsingleton.elim (show PUnit.{o + 1} from F.obj x) PUnit.unit
  · exact hT.hom_ext _ _

variable [ModelCategory V]

theorem terminalEnrichedCat_isLocallyFibrant {T : V} (hT : IsTerminal T) :
    IsLocallyFibrant (V := V) (terminalEnrichedCat hT) := by
  intro x y
  change IsFibrant T
  exact (isFibrant_iff_of_isTerminal (𝟙 T) hT).2 inferInstance

theorem isLocallyFibrant_iff_terminalCollapse_hasHomFibrations
    {T : V} (hT : IsTerminal T) (C : EnrichedCat.{w,u,w} V) :
    IsLocallyFibrant (V := V) C ↔ HasHomFibrations (terminalCollapse hT C) := by
  constructor
  · intro hC x y
    exact (isFibrant_iff_of_isTerminal (hT.from (x ⟶[V] y)) hT).1 (hC x y)
  · intro hC x y
    exact (isFibrant_iff_of_isTerminal (hT.from (x ⟶[V] y)) hT).2 (hC x y)

variable [(weakEquivalences V).IsMonoidal]

local notation "Q" => homotopyBase V
local notation "H" => LocalizedMonoidal (MorphismProperty.Q (weakEquivalences V))
  (weakEquivalences V) (Iso.refl _)

theorem homotopyArrow_eId {C : EnrichedCat.{w,u,w} V} (x : C) :
    strongHomotopyArrow (eId V x) = 𝟙 (strongHomotopyObject x) :=
  ForgetEnrichment.homOf_eId H (show TransportEnrichment Q C from x)

theorem isEnrichedEquivalence_eId {C : EnrichedCat.{w,u,w} V} (x : C) :
    IsStrongEnrichedEquivalence (eId V x) := by
  change IsIso (strongHomotopyArrow (eId V x))
  rw [homotopyArrow_eId]
  infer_instance

/-- The strict lifting condition for the collapse, using the source identity point. -/
theorem terminalCollapse_equivalenceLifting {T : V} (hT : IsTerminal T)
    (C : EnrichedCat.{w,u,w} V)
    (x : C) (y : terminalEnrichedCat hT)
    (f : 𝟙_ V ⟶ ((terminalCollapse hT C).obj x ⟶[V] y))
    (_ : IsStrongEnrichedEquivalence f) :
    ∃ (y' : C) (h : (terminalCollapse hT C).obj y' = y) (g : 𝟙_ V ⟶ (x ⟶[V] y')),
      IsStrongEnrichedEquivalence g ∧
        g ≫ FilteredEnrichedColimits.mapHom (terminalCollapse hT C) rfl h = f := by
  have h : (terminalCollapse hT C).obj x = y :=
    Subsingleton.elim PUnit.unit (show PUnit.{w + 1} from y)
  exact ⟨x, h, eId V x, isEnrichedEquivalence_eId x, hT.hom_ext _ _⟩

variable [MonoidalModelPushoutProduct V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

/-- The ordinary isofibration condition for the collapse, via the strict lifting comparison. -/
theorem terminalCollapse_homotopyIsofibration (allCofibrant : ∀ X : V, IsCofibrant X)
    {T : V} (hT : IsTerminal T) (C : EnrichedCat.{w,u,w} V) (hC : IsLocallyFibrant (V := V) C) :
    ∀ (x : strongHomotopyCategory C) (y : strongHomotopyCategory (terminalEnrichedCat hT))
      (e : (forgetHo (terminalCollapse hT C)).obj x ≅ y),
      ∃ (y' : strongHomotopyCategory C) (h : (forgetHo (terminalCollapse hT C)).obj y' = y)
        (g : x ≅ y'),
        (forgetHo (terminalCollapse hT C)).map g.hom ≫ eqToHom h = e.hom :=
  (strongHomotopyIsofibration_iff_equivalenceLifting allCofibrant (terminalCollapse hT C)
    ((isLocallyFibrant_iff_terminalCollapse_hasHomFibrations hT C).1 hC)
    (terminalEnrichedCat_isLocallyFibrant hT)).2 (terminalCollapse_equivalenceLifting hT C)

end

end HigherToposTheory.EnrichedModel

namespace HigherToposTheory.EnrichedModel

noncomputable section

attribute [local instance] enrichedCategory
set_option backward.isDefEq.respectTransparency false

open WalkingArrow (Obj)
open FilteredEnrichedColimits (castHom mapHom)

universe w u

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [ModelCategory V]
  [(weakEquivalences V).IsMonoidal]

/-- The original local fibration condition consists of Hom fibrations and
isomorphism lifting on the original localized homotopy categories. -/
def IsLocalFibration {C D : EnrichedCat.{w,u,w} V} (F : C ⟶ D) : Prop :=
  HasHomFibrations F ∧
    ∀ (x : strongHomotopyCategory C) (y : strongHomotopyCategory D) (e : (forgetHo F).obj x ≅ y),
      ∃ (y' : strongHomotopyCategory C) (h : (forgetHo F).obj y' = y) (g : x ≅ y'),
        (forgetHo F).map g.hom ≫ eqToHom h = e.hom

variable [HasInitial V] [MonoidalModelPushoutProduct V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [ModelCategory (EnrichedCat.{w,u,w} V)]

variable {I J : Type w} {S T : I → V} {K L : J → V} {g : ∀ t, S t ⟶ T t}

omit [MonoidalModelPushoutProduct V] in
private theorem locallyFibrant_of_enrichedFibrant
    (hV : weakSaturation.{w} (ofHoms g) = cofibrations V)
    (hE : cofibrations (EnrichedCat.{w,u,w} V) = weakSaturation.{w} (mixedGenerators g))
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
    (C : EnrichedCat.{w,u,w} V) [IsFibrant C] : IsLocallyFibrant (V := V) C := by
  let F := terminalCollapse (terminalIsTerminal (C := V)) C
  let : Fibration F := (isFibrant_iff_of_isTerminal F
    (terminalEnrichedCat_isTerminal terminalIsTerminal)).1 inferInstance
  exact (isLocallyFibrant_iff_terminalCollapse_hasHomFibrations terminalIsTerminal C).2
    (hasHomFibrations_of_fibration hV hE hW F)

private theorem localFibration_of_enrichedFibration
    (hV : weakSaturation.{w} (ofHoms g) = cofibrations V)
    (hE : cofibrations (EnrichedCat.{w,u,w} V) = weakSaturation.{w} (mixedGenerators g))
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
    (hProper : IsLeftProper (EnrichedCat.{w,u,w} V)) (hInv : EnrichedInvertibility (V := V))
    (allCofibrant : ∀ X : V, IsCofibrant X)
    {C D : EnrichedCat.{w,u,w} V} (F : C ⟶ D) [Fibration F] [IsFibrant D] :
    IsLocalFibration F := by
  let := allCofibrant (𝟙_ V)
  have hF := hasHomFibrations_of_fibration hV hE hW F
  refine ⟨hF, (strongHomotopyIsofibration_iff_equivalenceLifting allCofibrant F hF
    (locallyFibrant_of_enrichedFibrant hV hE hW D)).2 ?_⟩
  exact lifts_enrichedEquivalence_of_fibration hV hE hW hProper hInv allCofibrant F

omit [ModelCategory (EnrichedCat.{w,u,w} V)] in
/-- Replace a target object by one in the image of the weak comparison, with
an actual enriched equivalence over the strict identity of its base object. -/
private theorem verticalEquivalenceClassifier (allCofibrant : ∀ X : V, IsCofibrant X)
    {C C' D : EnrichedCat.{w,u,w} V} (u : C ⟶ C') (p : C' ⟶ D)
    (hu : enrichedWeakEquivalences V u) (hp : HasHomFibrations p) (hD : IsLocallyFibrant (V := V) D)
    (hF : IsLocalFibration (u ≫ p)) (z : C') :
    ∃ (x : C) (a : walkingArrow (𝟙_ V) ⟶ C'),
      a.obj Obj.source = u.obj x ∧ a.obj Obj.target = z ∧
      IsIso (localizedClassifiedEdge a) ∧ a ≫ p = identityArrowClassifier (p.obj z) := by
  obtain ⟨x, ⟨e⟩⟩ := hu.2.mem_essImage (strongHomotopyObject z)
  let Lifts (F : strongHomotopyCategory C ⥤ strongHomotopyCategory D) :=
    ∀ (x : strongHomotopyCategory C) (y : strongHomotopyCategory D) (e : F.obj x ≅ y),
      ∃ (x' : strongHomotopyCategory C) (h : F.obj x' = y) (l : x ≅ x'),
        F.map l.hom ≫ eqToHom h = e.hom
  have hLifts : Lifts (forgetHo (u ≫ p)) := hF.2
  have hpLifts : Lifts (forgetHo u ⋙ forgetHo p) := (forgetHo_comp u p) ▸ hLifts
  obtain ⟨x', e', h, he⟩ := normalizeIsoOverBase (forgetHo u) (forgetHo p) hpLifts e
  let a₀ : C := x'
  let d := p.obj (u.obj a₀)
  have h' : p.obj z = d := h
  obtain ⟨a, ha, hpa⟩ := (lifts_strongHomotopyIso_iff allCofibrant p hp hD h' (eId V d)).1
    ⟨e', he.trans (homotopyArrow_eId d).symm⟩
  let f : walkingArrow.{w,w,u} (𝟙_ V) ⟶ C' := WalkingArrow.desc (𝟙_ V) (u.obj a₀) z a
  refine ⟨a₀, f, rfl, rfl, ha, ?_⟩
  have hf : f ≫ p = identityArrowClassifier d := by
    let ident : walkingArrow.{w,w,u} (𝟙_ V) ⟶ D := WalkingArrow.desc (𝟙_ V) d d (eId V d)
    have hIdent : identityArrowClassifier d = ident := identityArrowClassifier_eq_desc d
    rw [hIdent]
    have ht : (f ≫ p).obj Obj.target = ident.obj Obj.target := h'
    refine WalkingArrow.ext (𝟙_ V) (F := f ≫ p) (G := ident) rfl ht ?_
    change (a ≫ p.map (u.obj a₀) z) ≫ castHom rfl h' = eId V d
    rw [Category.assoc]
    exact hpa
  exact hf.trans (congrArg identityArrowClassifier h'.symm)

variable [IsLocallyPresentable.{w} (EnrichedCat.{w,u,w} V)]

/-- The lifting step in the converse for an arbitrary original cofibration.
The first rectification keeps the old source and the given base map. The
remaining lift uses the actual chosen object labels. -/
private theorem liftAlongOriginalCofibration
    (j : ∀ t, K t ⟶ L t) (hJ : (ofHoms j).rlp = fibrations V)
    (hV : weakSaturation.{w} (ofHoms g) = cofibrations V)
    (hE : cofibrations (EnrichedCat.{w,u,w} V) = weakSaturation.{w} (mixedGenerators g))
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
    (hProper : IsLeftProper (EnrichedCat.{w,u,w} V)) (hInv : EnrichedInvertibility (V := V))
    (allCofibrant : ∀ X : V, IsCofibrant X)
    {A B C C' D : EnrichedCat.{w,u,w} V} [IsFibrant D] (G : A ⟶ B) [Cofibration G]
    (u : C ⟶ C') (p : C' ⟶ D) [Fibration p] (hu : enrichedWeakEquivalences V u)
    (hF : IsLocalFibration (u ≫ p)) (v : A ⟶ C) (α : B ⟶ C') (w : G ≫ α = v ≫ u) :
    ∃ β : B ⟶ C, G ≫ β = v ∧ β ≫ (u ≫ p) = α ≫ p := by
  let := allCofibrant (𝟙_ V)
  have hD := locallyFibrant_of_enrichedFibrant hV hE hW D
  have hP := hasHomFibrations_of_fibration hV hE hW p
  choose x a hx hy ha haOver using fun b : Missing G ↦
    verticalEquivalenceClassifier allCofibrant u p hu hP hD hF (α.obj b.val)
  let q := factorizationData (cofibrations _) (trivialFibrations _) (walkingArrowToIsomorphism V)
  let : Cofibration q.i := (cofibration_iff _).2 q.hi
  let : WeakEquivalence q.p := (weakEquivalence_iff _).2 q.hp.2
  let Q := enrichedPointCylinder hW q.i q.p
  let : Q.IsGood := enrichedPointCylinder_isGood hV hE.symm (allCofibrant _) hW q.i q.p
  let : IsCofibrant (point.{w,w,u} V) := isCofibrant_enrichedPoint hE
  let H (b : Missing G) :=
    let : IsIso (localizedClassifiedEdge (a b)) := ha b
    Classical.choice (enrichedEndpointHomotopy_over hW hProper hInv q.i q.p q.fac
      (a b) p (p.obj (α.obj b.val)) (haOver b))
  have hStart (b : Missing G) : Q.i₁ ≫ (H b).h.left = selectObject V (α.obj b.val) :=
    (congrArg (fun t ↦ Over.Hom.left t) (H b).h₁).trans (congrArg (selectObject V) (hy b))
  have hStop (b : Missing G) : Q.i₀ ≫ (H b).h.left = selectObject V (u.obj (x b)) :=
    (congrArg (fun t ↦ Over.Hom.left t) (H b).h₀).trans (congrArg (selectObject V) (hx b))
  obtain ⟨_, hk, hBij, _⟩ := objectFirst_factorization G g hE
  let : Cofibration (remaining G) := hk
  obtain ⟨α', hαOld, hαOver, hαNew⟩ := rectifyAdjoinedLabels G p α (α ≫ p) rfl
    (fun b ↦ u.obj (x b)) (fun _ ↦ Q.toPrecylinder) (fun b ↦ (H b).h.left)
    (fun b ↦ Over.w (H b).h) hStart hStop
  let a' : adjoined G ⟶ C := EnrichedCoproducts.desc (objectFamily G)
    (fun | none => v | some b => selectObject V (x b))
  have hOld : old G ≫ a' = v := EnrichedCoproducts.ι_desc _ _ none
  have hNew (b : Missing G) : newPoint G b ≫ a' = selectObject V (x b) :=
    EnrichedCoproducts.ι_desc _ _ (some b)
  have hα' : remaining G ≫ α' = a' ≫ u := by
    apply EnrichedCoproducts.hom_ext (objectFamily G)
    intro t
    cases t with
    | none =>
      change old G ≫ remaining G ≫ α' = old G ≫ a' ≫ u
      rw [old_remaining_assoc, hαOld, w, ← Category.assoc, hOld]
    | some b =>
      change newPoint G b ≫ remaining G ≫ α' = newPoint G b ≫ a' ≫ u
      rw [newPoint_remaining_assoc, ← Category.assoc (newPoint G b), hNew]
      exact point_ext' (hαNew b)
  let s (b : B) : C := a'.obj ((hBij.2 b).choose)
  have hs (z : adjoined G) : s ((remaining G).obj z) = a'.obj z :=
    congrArg a'.obj (hBij.1 ((hBij.2 ((remaining G).obj z)).choose_spec))
  have hsOver (b : B) : u.obj (s b) = α'.obj b := by
    obtain ⟨z,rfl⟩ := hBij.2 b
    rw [hs]
    exact (congrArg (fun t : adjoined G ⟶ C' ↦ t.obj z) hα').symm
  have hWalk : homCells j ≤ trivialCofibrations (EnrichedCat.{w,u,w} V) := by
    rintro X Y f ⟨t⟩
    refine walkingArrowMap_isTrivialCofibration hV hE hW (j t) ?_
    rw [← fibrations_llp, ← hJ]
    exact le_llp_rlp _ _ ⟨t⟩
  obtain ⟨β, hβ, hβOver⟩ := liftAfterObjectRectification g j hE hJ hV hW hWalk
    (remaining G) u p hu.1 hF.1 a' α' hα' s hs hsOver
  refine ⟨β, ?_, hβOver.trans hαOver⟩
  rw [← old_remaining G, Category.assoc, hβ, hOld]

/-- HTT Theorem A.3.2.24 (2) in the actual A.3.2.4 model. A functor into
an enriched fibrant target is a model fibration exactly when it is a local fibration. -/
theorem fibration_iff_isLocalFibration
    (j : ∀ t, K t ⟶ L t) (hJ : (ofHoms j).rlp = fibrations V)
    (hV : weakSaturation.{w} (ofHoms g) = cofibrations V)
    (hE : cofibrations (EnrichedCat.{w,u,w} V) = weakSaturation.{w} (mixedGenerators g))
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
    (hProper : IsLeftProper (EnrichedCat.{w,u,w} V)) (hInv : EnrichedInvertibility (V := V))
    (allCofibrant : ∀ X : V, IsCofibrant X)
    {C D : EnrichedCat.{w,u,w} V} (F : C ⟶ D) [IsFibrant D] :
    Fibration F ↔ IsLocalFibration F := by
  constructor
  · intro hF
    let := hF
    exact localFibration_of_enrichedFibration hV hE hW hProper hInv allCofibrant F
  · intro hF
    let q := factorizationData (trivialCofibrations _) (fibrations _) F
    let : Fibration q.p := (fibration_iff _).2 q.hp
    have hu : enrichedWeakEquivalences V q.i := by
      rw [← hW]
      exact (weakEquivalence_iff _).1 ((mem_trivialCofibrations_iff _).1 q.hi).2
    have hF' : IsLocalFibration (q.i ≫ q.p) := q.fac.symm ▸ hF
    rw [fibration_iff, ← trivialCofibrations_rlp]
    intro A B G hG
    let := ((mem_trivialCofibrations_iff _).1 hG).1
    let := ((mem_trivialCofibrations_iff _).1 hG).2
    refine ⟨?_⟩
    intro v d sq
    let sq' : CommSq (v ≫ q.i) G q.p d := ⟨by rw [Category.assoc, q.fac, sq.w]⟩
    obtain ⟨l⟩ := (inferInstance : HasLiftingProperty G q.p).sq_hasLift sq' |>.exists_lift
    obtain ⟨β, hβ, hβOver⟩ := liftAlongOriginalCofibration j hJ hV hE hW hProper hInv
      allCofibrant G q.i q.p hu hF' v l.l l.fac_left
    exact CommSq.HasLift.mk' ⟨β, hβ, (by simpa only [q.fac, l.fac_right] using hβOver)⟩

/-- HTT Theorem A.3.2.24 (1). The original terminal enriched category
exhibits the equivalence of enriched fibrancy and fibrancy of every original Hom. -/
theorem isFibrant_iff_isLocallyFibrant
    (j : ∀ t, K t ⟶ L t) (hJ : (ofHoms j).rlp = fibrations V)
    (hV : weakSaturation.{w} (ofHoms g) = cofibrations V)
    (hE : cofibrations (EnrichedCat.{w,u,w} V) = weakSaturation.{w} (mixedGenerators g))
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
    (hProper : IsLeftProper (EnrichedCat.{w,u,w} V)) (hInv : EnrichedInvertibility (V := V))
    (allCofibrant : ∀ X : V, IsCofibrant X) (C : EnrichedCat.{w,u,w} V) :
    IsFibrant C ↔ IsLocallyFibrant (V := V) C := by
  constructor
  · intro hC
    let := hC
    exact locallyFibrant_of_enrichedFibrant hV hE hW C
  · intro hC
    let := allCofibrant (𝟙_ V)
    let T := terminalEnrichedCat (terminalIsTerminal (C := V))
    let hT : IsTerminal T := terminalEnrichedCat_isTerminal terminalIsTerminal
    let F : C ⟶ T := terminalCollapse (terminalIsTerminal (C := V)) C
    let : IsFibrant T := (isFibrant_iff_of_isTerminal (𝟙 T) hT).2 inferInstance
    have hF : IsLocalFibration F :=
      ⟨(isLocallyFibrant_iff_terminalCollapse_hasHomFibrations terminalIsTerminal C).1 hC,
        terminalCollapse_homotopyIsofibration allCofibrant terminalIsTerminal C hC⟩
    exact (isFibrant_iff_of_isTerminal F hT).2
      ((fibration_iff_isLocalFibration j hJ hV hE hW hProper hInv allCofibrant F).2 hF)

end

end HigherToposTheory.EnrichedModel
