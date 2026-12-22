module

public import HigherToposTheory.Chapter4.CoproductColimits
public import HigherToposTheory.Chapter7.PointedGroupObjects
public import HigherToposTheory.Chapter7.ProductFiniteLimits

import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter4.KappaSmallColimits
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import all HigherToposTheory.Chapter4.OrdinaryNerveCocones
import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.SquareShapeComparison
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Limits.Opposites
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Preservation of group objects by finite-product-preserving functors

Formalization of [HTT Corollary 7.2.2.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=743)
(April 9, 2017, PDF p. 743, printed p. 725), together with the face-product characterization of
group objects (HTT Proposition 7.2.2.4) used in its proof:

* **Finite-product predicates** (`PreservesFinalObjects`, `PreservesBinaryProducts`,
  `PreservesFiniteProductDiagrams`, `AdmitsFiniteProducts`): diagram-level preservation of final
  objects, binary products, and arbitrary finite products `nerve (Discrete A)` (`[Finite A]`) in
  ∞-categories, together with implications from `PreservesFiniteProductDiagrams` to
  `PreservesFinalObjects` and `PreservesBinaryProducts`, from `PreservesFiniteLimitDiagrams` and
  `IsLeftExact` to `PreservesFiniteProductDiagrams`, and from ordinary
  `CategoryTheory.Limits.PreservesFiniteProducts` to `PreservesFiniteProductDiagrams (nerveMap F)`.
* **Face-product characterization (HTT Proposition 7.2.2.4)** (`faceProductSpan`,
  `faceProductSpan_comp`, `isGroupObject_iff_faceProductSpan`, `isLeftExactAt_of_isFinal`):
  for any simplicial object `U` of `C`, `U` is a group object if and only if `U₀` is final in `C`
  and for every decomposition `[n] = S ∪ T` with `S ∩ T = {s}`, the span
  `faceProductSpan U S T s h` exhibits `U_n` as a binary product of `U(S)` and `U(T)` in `C`.
* **HTT Corollary 7.2.2.5** (`IsGroupObject.comp_of_preservesFinalObjects_and_binaryProducts`,
  `IsGroupObject.comp_of_preservesFiniteProductDiagrams`,
  `mem_groupObjects_postcomp_of_preservesFiniteProductDiagrams`,
  `range_groupObjects_postcomp_le`, `groupObjectsMapOfPreservesFiniteProducts`):
  if `f : C ⟶ D` preserves finite products (in fact, even just final objects and binary products),
  then postcomposition `(ihom (simplexCategoryNerve.{u}).op).map f : C^{Δᵒᵖ} ⟶ D^{Δᵒᵖ}` carries
  group objects of `C` to group objects of `D`, and restricts to a functor
  `groupObjectsMapOfPreservesFiniteProducts f hf : groupObjects C ⟶ groupObjects D`.
  No finite-product existence or quasicategory hypotheses on `C` and `D` are needed, so the
  theorem applies in particular whenever `C` and `D` are ∞-categories admitting finite products.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Finite-product existence and preservation in ∞-categories -/

/-- A simplicial set `C` admits finite products if every finite family of objects in `C` has a
product in the sense of `IsProduct`. -/
@[expose] def AdmitsFiniteProducts (C : SSet.{u}) : Prop :=
  ∀ (A : Type u) [Finite A] (X : A → C _⦋0⦌),
    ∃ c : (simplicialOvercategory (discreteDiagram X)) _⦋0⦌, IsProduct X c

/-- A morphism `f : C ⟶ D` preserves final objects if it carries every final vertex of `C` to a
final vertex of `D`. -/
@[expose] def PreservesFinalObjects {C D : SSet.{u}} (f : C ⟶ D) : Prop :=
  ∀ x : C _⦋0⦌, IsFinal C x → IsFinal D (f.app (op ⦋0⦌) x)

/-- A morphism `f : C ⟶ D` preserves binary products if it carries every binary product limit
diagram `Δ[0] ⋆ (Δ[0] ⨿ Δ[0]) ⟶ C` to a limit diagram in `D`. -/
@[expose] def PreservesBinaryProducts {C D : SSet.{u}} (f : C ⟶ D) : Prop :=
  ∀ q : simplicialJoin (Δ[0] : SSet.{u}) twoDiscrete.{u} ⟶ C,
    IsLimitDiagram q → IsLimitDiagram (q ≫ f)

/-- A morphism `f : C ⟶ D` preserves finite products if for every finite type `A : Type u`, it
carries every `A`-indexed product diagram `Δ[0] ⋆ N(Discrete A) ⟶ C` to a product diagram in
`D`. -/
@[expose] def PreservesFiniteProductDiagrams {C D : SSet.{u}} (f : C ⟶ D) : Prop :=
  ∀ (A : Type u) [Finite A]
    (q : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ C),
    IsProductDiagram q → IsProductDiagram (q ≫ f)

/-- `IsFinal C x` is equivalent to `IsInitial C.op (opObjEquiv.symm x)`. -/
private theorem isFinal_iff_isInitial_op' {C : SSet.{u}} (x : C _⦋0⦌) :
    IsFinal C x ↔ IsInitial C.op (opObjEquiv.symm x) := by
  let e := (opFunctorCompOpFunctorIso.app C).symm
  have h : e.hom.app (op ⦋0⦌) x = opObjEquiv.symm (opObjEquiv.symm x) := rfl
  change IsFinal C x ↔ IsFinal C.op.op (opObjEquiv.symm (opObjEquiv.symm x))
  rw [← h]
  refine ⟨fun hx ↦ hx.map_iso e, fun hx ↦ ?_⟩
  have hx' := hx.map_iso e.symm
  change IsFinal C (e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x)) at hx'
  rwa [Iso.hom_inv_id_app_apply] at hx'

set_option backward.isDefEq.respectTransparency false in
/-- For an initial (empty) simplicial set `E`, a left cone `Δ[0] ⋆ E ⟶ C` is a limit diagram if
and only if its cone vertex is final in `C`. -/
theorem isLimitDiagram_iff_isFinal_of_isInitial {E C : SSet.{u}} (hE : Limits.IsInitial E)
    (q : simplicialJoin (Δ[0] : SSet.{u}) E ⟶ C) :
    IsLimitDiagram q ↔ IsFinal C (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) E ≫ q)) := by
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have hEop : Limits.IsInitial E.op := hE.isInitialObj SSet.opFunctor
  rw [isLimitDiagram_iff_isColimitDiagram_opposite q,
    isColimitDiagram_iff_isInitial_of_isInitial hEop (oppositeLimitConeDiagram q),
    isFinal_iff_isInitial_op']
  have hcone : SSet.yonedaEquiv (simplicialJoinInr E.op (Δ[0] : SSet.{u}) ≫
      oppositeLimitConeDiagram q) =
      opObjEquiv.symm (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) E ≫ q)) := by
    have hcomp : simplicialJoinInr E.op (Δ[0] : SSet.{u}) ≫ (simplicialLeftConeOpIso E).inv =
        (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u}) E) := by
      change simplicialRightConePoint.app E.op ≫ (simplicialLeftConeOpIso E).inv = _
      rw [Iso.comp_inv_eq]
      change simplicialJoinInr E.op Δ[0] = ((stdSimplex.opIso ⦋0⦌).inv ≫
        opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) E)) ≫
        (simplicialJoinOpIso (Δ[0] : SSet.{u}) E).hom ≫
        simplicialJoinBifunctor.map (𝟙 E.op ×ₘ (stdSimplex.opIso ⦋0⦌).hom)
      rw [Category.assoc]
      change _ = (stdSimplex.opIso ⦋0⦌).inv ≫
        (opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) E) ≫
          (simplicialJoinOpIso (Δ[0] : SSet.{u}) E).hom) ≫
        simplicialJoinBifunctor.map (𝟙 E.op ×ₘ (stdSimplex.opIso ⦋0⦌).hom)
      rw [simplicialJoinOpIso_inl]
      have hn := LeanFormalizations.Quasicategories.simplicialJoinInr_naturality
        (𝟙 E.op) (stdSimplex.opIso ⦋0⦌).hom
      exact ((congrArg ((stdSimplex.opIso ⦋0⦌).inv ≫ ·) hn).trans
        (by rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]; rfl)).symm
    have hq : simplicialJoinInr E.op (Δ[0] : SSet.{u}) ≫ oppositeLimitConeDiagram q =
        (stdSimplex.opIso ⦋0⦌).inv ≫
          opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u}) E ≫ q) := by
      unfold oppositeLimitConeDiagram
      rw [← Category.assoc, hcomp, Category.assoc, opFunctor.map_comp]
    rw [hq, yonedaEquiv_map_op]
  rw [hcone]

/-- A morphism preserving finite product diagrams preserves final objects (the empty product). -/
theorem PreservesFiniteProductDiagrams.preservesFinalObjects {C D : SSet.{u}} {f : C ⟶ D}
    (hf : PreservesFiniteProductDiagrams f) : PreservesFinalObjects f := by
  intro x hx
  let E : SSet.{u} := nerve (Discrete PEmpty.{u + 1})
  let hE : Limits.IsInitial E := isInitialNerveDiscretePEmpty.{u}
  let q : simplicialJoin (Δ[0] : SSet.{u}) E ⟶ C := SSet.const x
  have hq : IsProductDiagram q := by
    rw [IsProductDiagram, isLimitDiagram_iff_isFinal_of_isInitial hE q]
    have hcomp : simplicialJoinInl (Δ[0] : SSet.{u}) E ≫ q = SSet.const x := SSet.comp_const _ _
    rw [hcomp, SSet.yonedaEquiv_const]
    exact hx
  have hqf := (isLimitDiagram_iff_isFinal_of_isInitial hE (q ≫ f)).1 (hf PEmpty.{u + 1} q hq)
  have hcomp' : simplicialJoinInl (Δ[0] : SSet.{u}) E ≫ (q ≫ f) =
      SSet.const (f.app (op ⦋0⦌) x) := by
    rw [← Category.assoc, SSet.comp_const, SSet.const_comp]
  rwa [hcomp', SSet.yonedaEquiv_const] at hqf

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the opposite cone diagram in the diagram shape. -/
private theorem oppositeLimitConeDiagram_restrict' {A B X : SSet.{u}} (j : A ⟶ B)
    (q : simplicialLeftCone B ⟶ X) :
    oppositeLimitConeDiagram
        (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ j) ≫ q) =
      simplicialJoinBifunctor.map (opFunctor.map j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        oppositeLimitConeDiagram q := by
  have h : (simplicialLeftConeOpIso A).inv ≫
        opFunctor.map (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ j)) =
      simplicialJoinBifunctor.map (opFunctor.map j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialLeftConeOpIso B).inv := by
    apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinOpIso
      (Δ[0] : SSet.{u}) B).hom).1
    simp only [simplicialLeftConeOpIso, Iso.trans_inv, Functor.mapIso_inv, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    have hNat := LeanFormalizations.Quasicategories.simplicialJoinOpIso_naturality
      (𝟙 (Δ[0] : SSet.{u})) j
    rw [opFunctor.map_id] at hNat
    have hNat' := hNat
    change opFunctor.map (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ j)) ≫ _ = _ at hNat'
    rw [hNat', Iso.inv_hom_id_assoc]
    have hp : ((Iso.refl A.op).prod (stdSimplex.opIso ⦋0⦌)).inv ≫
        (opFunctor.map j ×ₘ 𝟙 ((Δ[0] : SSet.{u}).op)) =
      (opFunctor.map j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        ((Iso.refl B.op).prod (stdSimplex.opIso ⦋0⦌)).inv :=
        Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm)
    have hm := congrArg simplicialJoinBifunctor.map hp
    simp only [Functor.map_comp] at hm
    exact hm
  simp only [oppositeLimitConeDiagram, Functor.map_comp, ← Category.assoc, h]

set_option backward.isDefEq.respectTransparency false in
/-- Precomposition with an isomorphism on the diagram shape preserves and reflects limit diagrams. -/
private theorem isLimitDiagram_iff_of_iso_shape {K K' C : SSet.{u}} (e : K' ≅ K)
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) :
    IsLimitDiagram q ↔
      IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ q) := by
  let q' : simplicialJoin (Δ[0] : SSet.{u}) K' ⟶ C :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ q
  rw [isLimitDiagram_iff_isColimitDiagram_opposite q,
    isLimitDiagram_iff_isColimitDiagram_opposite q']
  have hnat : oppositeLimitConeDiagram q' =
      simplicialJoinBifunctor.map (opFunctor.map e.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        oppositeLimitConeDiagram q :=
    oppositeLimitConeDiagram_restrict' e.hom q
  rw [hnat]
  exact isColimitDiagram_iff_of_iso (opFunctor.mapIso e) (oppositeLimitConeDiagram q)

/-- Canonical isomorphism `twoDiscrete ≅ nerve (Discrete (ULift Bool))` via
`discreteNerveIsoCoproduct`. -/
private def twoDiscreteIsoNerveDiscreteBool :
    twoDiscrete.{u} ≅ nerve (Discrete (ULift.{u} Bool)) :=
  let eCoprod : twoDiscrete.{u} ≅ ∐ fun _ : ULift.{u} Bool ↦ (Δ[0] : SSet.{u}) :=
    { hom := coprod.desc
        (Sigma.ι (fun _ : ULift.{u} Bool ↦ (Δ[0] : SSet.{u})) ⟨false⟩)
        (Sigma.ι (fun _ : ULift.{u} Bool ↦ (Δ[0] : SSet.{u})) ⟨true⟩)
      inv := Sigma.desc fun b ↦ match b.down with
        | false => coprod.inl
        | true => coprod.inr
      hom_inv_id := by
        apply coprod.hom_ext
        · rw [← Category.assoc, coprod.inl_desc, Sigma.ι_comp_desc, Category.comp_id]
        · rw [← Category.assoc, coprod.inr_desc, Sigma.ι_comp_desc, Category.comp_id]
      inv_hom_id := by
        apply Sigma.hom_ext
        rintro ⟨b⟩
        cases b
        · rw [← Category.assoc, Sigma.ι_comp_desc, coprod.inl_desc, Category.comp_id]
        · rw [← Category.assoc, Sigma.ι_comp_desc, coprod.inr_desc, Category.comp_id] }
  eCoprod ≪≫ (discreteNerveIsoCoproduct (ULift.{u} Bool)).symm

/-- A morphism preserving finite product diagrams preserves binary products. -/
theorem PreservesFiniteProductDiagrams.preservesBinaryProducts {C D : SSet.{u}} {f : C ⟶ D}
    (hf : PreservesFiniteProductDiagrams f) : PreservesBinaryProducts f := by
  intro q hq
  let e := twoDiscreteIsoNerveDiscreteBool.{u}
  have h1 : IsProductDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.inv) ≫ q) :=
    (isLimitDiagram_iff_of_iso_shape e.symm q).1 hq
  have h2 := hf (ULift.{u} Bool) _ h1
  rw [Category.assoc] at h2
  exact (isLimitDiagram_iff_of_iso_shape e.symm (q ≫ f)).2 h2

/-- The nerve of a finite discrete category is a finite simplicial set. -/
theorem finite_nerve_discrete (A : Type u) [Finite A] : (nerve (Discrete A)).Finite := by
  have hN : Finite (SSet.N (nerve (Discrete A))) := by
    refine Finite.of_injective
      (fun x : SSet.N (nerve (Discrete A)) ↦ (x.simplex.obj 0).as) ?_
    intro x₁ x₂ hEq
    have hdeg_zero : ∀ x : SSet.N (nerve (Discrete A)), x.dim = 0 := by
      intro x
      cases x with
      | mk d v =>
        cases d with
        | zero => rfl
        | succ m =>
          exfalso
          apply v.property
          rw [SSet.mem_degenerate_iff]
          let φ : ⦋m + 1⦌ ⟶ ⦋0⦌ := SimplexCategory.const ⦋m + 1⦌ ⦋0⦌ 0
          have hφ : Epi φ := by
            rw [SimplexCategory.epi_iff_surjective]
            intro b
            exact ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩
          refine ⟨0, Nat.zero_lt_succ m, φ, hφ, nerveVertex (v.val.obj 0), ?_⟩
          refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
          exact Discrete.ext (Discrete.eq_of_hom
            (show Discrete.mk (v.val.obj 0).as ⟶ Discrete.mk (v.val.obj i).as from
              v.val.map (homOfLE (Fin.zero_le i))))
    have h1 := hdeg_zero x₁
    have h2 := hdeg_zero x₂
    cases x₁ with
    | mk d₁ v₁ =>
      cases x₂ with
      | mk d₂ v₂ =>
        simp only [SSet.N.mk_dim] at h1 h2
        subst h1; subst h2
        have hv : v₁ = v₂ := by
          apply Subtype.ext
          apply ComposableArrows.ext₀
          exact Discrete.ext hEq
        subst hv
        rfl
  exact ⟨hN⟩

/-- Any functor preserving all finite limit diagrams preserves finite product diagrams. -/
theorem PreservesFiniteLimitDiagrams.preservesFiniteProductDiagrams {C D : SSet.{u}} {f : C ⟶ D}
    (hf : PreservesFiniteLimitDiagrams f) : PreservesFiniteProductDiagrams f := by
  intro A _ q hq
  have : (nerve (Discrete A)).Finite := finite_nerve_discrete A
  exact hf (nerve (Discrete A)) q hq

/-- Any left exact functor (HTT Remark 5.3.2.2) preserves finite product diagrams. -/
theorem IsLeftExact.preservesFiniteProductDiagrams {C D : SSet.{u}} {f : C ⟶ D}
    (hf : IsLeftExact f) : PreservesFiniteProductDiagrams f := by
  intro A _ q hq
  have : (nerve (Discrete A)).Finite := finite_nerve_discrete A
  exact hf.isLimitDiagram_postcomp this hq

/-! ### Section 2: Ordinary-category bridge for finite-product-preserving functors -/

private theorem coconeJoinExtension_comp {I C D : Type u} [SmallCategory I]
    [SmallCategory C] [SmallCategory D] {G : I ⥤ C} (c : Cocone G) (H : C ⥤ D) :
    coconeJoinExtension ((Functor.const (ULift.{u} (Fin 1))).obj c) ⋙ H =
      coconeJoinExtension ((Functor.const (ULift.{u} (Fin 1))).obj (H.mapCocone c)) := by
  refine CategoryTheory.Functor.ext (fun x ↦ by cases x <;> rfl) ?_
  intro x y f
  cases f using Join.homInduction with
  | left a b g =>
    change H.map (G.map g) = 𝟙 _ ≫ (G ⋙ H).map g ≫ 𝟙 _
    simp
  | right a b g =>
    change H.map (𝟙 c.pt) = 𝟙 _ ≫ 𝟙 (H.obj c.pt) ≫ 𝟙 _
    simp
  | edge a b =>
    change H.map (c.ι.app a) = 𝟙 _ ≫ (H.mapCocone c).ι.app a ≫ 𝟙 _
    simp

set_option backward.isDefEq.respectTransparency false in
private theorem nerveCoconeDiagram_postcomp {I C D : Type u} [SmallCategory I]
    [SmallCategory C] [SmallCategory D] {G : I ⥤ C} (c : Cocone G) (H : C ⥤ D) :
    nerveCoconeDiagram c ≫ nerveMap H = nerveCoconeDiagram (H.mapCocone c) := by
  let e : simplicialJoin (nerve I) (nerve (ULift.{u} (Fin 1))) ≅
      simplicialJoin (nerve I) (Δ[0] : SSet.{u}) :=
    simplicialJoinBifunctor.mapIso ((Iso.refl (nerve I)).prod (stdSimplex.isoNerve.{u} 0).symm)
  apply (cancel_epi e.hom).1
  change simplicialJoinBifunctor.map (𝟙 (nerve I) ×ₘ (stdSimplex.isoNerve.{u} 0).inv) ≫
      (nerveCoconeDiagram c ≫ nerveMap H) =
    simplicialJoinBifunctor.map (𝟙 (nerve I) ×ₘ (stdSimplex.isoNerve.{u} 0).inv) ≫
      nerveCoconeDiagram (H.mapCocone c)
  rw [← Category.assoc, nerveCoconeDiagram_on_join, nerveCoconeDiagram_on_join, Category.assoc]
  congr 1
  have hcomp : nerveMap (coconeJoinExtension ((Functor.const (ULift.{u} (Fin 1))).obj c)) ≫
      nerveMap H =
      nerveMap (coconeJoinExtension ((Functor.const (ULift.{u} (Fin 1))).obj c) ⋙ H) :=
    (nerveFunctor.map_comp
      (coconeJoinExtension ((Functor.const (ULift.{u} (Fin 1))).obj c)).toCatHom H.toCatHom).symm
  rw [hcomp, coconeJoinExtension_comp]

private theorem exists_cocone_of_nerveCone {I C : Type u} [SmallCategory I] [SmallCategory C]
    (F : I ⥤ C) (q : simplicialJoin (nerve I) (Δ[0] : SSet.{u}) ⟶ nerve C)
    (hq : simplicialJoinInl (nerve I) (Δ[0] : SSet.{u}) ≫ q = nerveMap F) :
    ∃ c : Cocone F, nerveCoconeDiagram c = q := by
  let x := (simplicialUndercategoryVertexEquiv (nerveMap F)).symm ⟨q, hq⟩
  obtain ⟨c, hc⟩ := (nerveEquiv.symm.trans
    (Equiv.ofBijective _ (ConcreteCategory.bijective_of_isIso
      ((nerveCoconeIso F).hom.app (op ⦋0⦌))))).surjective x
  refine ⟨c, ?_⟩
  rw [nerveCoconeDiagram_eq_vertexEquiv]
  have hc' : ((nerveCoconeIso F).hom.app (op ⦋0⦌)) (nerveEquiv.symm c) = x := hc
  rw [hc']
  dsimp only [x]
  rw [Equiv.apply_symm_apply]

private theorem isColimitDiagram_iff_of_iso_target {K C D : SSet.{u}} (e : C ≅ D)
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram q ↔ IsColimitDiagram (q ≫ e.hom) := by
  let p := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ q
  let c := (simplicialUndercategoryVertexEquiv p).symm ⟨q, rfl⟩
  let c' := (simplicialUndercategoryVertexEquiv (p ≫ e.hom)).symm ⟨q ≫ e.hom, by
    rw [← Category.assoc]⟩
  have heq : IsColimitDiagram q ↔ IsInfinityColimit p c := by
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  have heq' : IsColimitDiagram (q ≫ e.hom) ↔ IsInfinityColimit (p ≫ e.hom) c' := by
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  rw [heq, heq']
  let φ := simplicialUndercategoryChange p (𝟙 K) e.hom (Category.id_comp _)
  let ψ := simplicialUndercategoryChange (p ≫ e.hom) (𝟙 K) e.inv
    (by rw [Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id])
  have hφψ : φ ≫ ψ = 𝟙 _ := by
    apply (simplicialUndercategoryHomEquiv p _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change, ← Category.id_comp φ,
      simplicialUndercategoryHomEquiv_change]
    simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    apply (simplicialUndercategoryHomEquiv (p ≫ e.hom) _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change, ← Category.id_comp ψ,
      simplicialUndercategoryHomEquiv_change]
    simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  let iso : simplicialUndercategory p ≅ simplicialUndercategory (p ≫ e.hom) := ⟨φ, ψ, hφψ, hψφ⟩
  have hc : iso.hom.app (op ⦋0⦌) c = c' := by
    apply (simplicialUndercategoryVertexEquiv (p ≫ e.hom)).injective
    apply Subtype.ext
    have hy : SSet.yonedaEquiv.symm (φ.app (op ⦋0⦌) c) = SSet.yonedaEquiv.symm c ≫ φ := by
      apply SSet.yonedaEquiv.injective
      simp
    have hv : (simplicialUndercategoryHomEquiv p Δ[0] (SSet.yonedaEquiv.symm c)).val = q := by
      rw [← simplicialUndercategoryVertexEquiv_apply_val]
      exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hv' : (simplicialUndercategoryVertexEquiv (p ≫ e.hom) c').val = q ≫ e.hom :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    calc (simplicialUndercategoryVertexEquiv (p ≫ e.hom) (iso.hom.app (op ⦋0⦌) c)).val
        = (simplicialUndercategoryHomEquiv (p ≫ e.hom) Δ[0]
            (SSet.yonedaEquiv.symm (φ.app (op ⦋0⦌) c))).val :=
          simplicialUndercategoryVertexEquiv_apply_val _ _
      _ = (simplicialUndercategoryHomEquiv (p ≫ e.hom) Δ[0]
            (SSet.yonedaEquiv.symm c ≫ φ)).val := by rw [hy]
      _ = simplicialJoinBifunctor.map (𝟙 K ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q ≫ e.hom := by
          rw [simplicialUndercategoryHomEquiv_change, hv]
      _ = q ≫ e.hom := by
          simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
      _ = (simplicialUndercategoryVertexEquiv (p ≫ e.hom) c').val := hv'.symm
  rw [← hc]
  let : IsIso iso.hom := iso.isIso_hom
  exact isInitial_iff_of_trivialKanFibrations (trivialKanFibrations.of_isIso iso.hom) c

set_option backward.isDefEq.respectTransparency false in
/-- If an ordinary functor `F : C ⥤ D` between small categories preserves limits of shape `I`, then
`nerveMap F : nerve C ⟶ nerve D` preserves all `nerve I`-shaped limit diagrams. -/
theorem isLimitDiagram_postcomp_nerveMap {I C D : Type u} [SmallCategory I]
    [SmallCategory C] [SmallCategory D] (F : C ⥤ D) [PreservesLimitsOfShape I F]
    (q : simplicialJoin (Δ[0] : SSet.{u}) (nerve I) ⟶ nerve C) (hq : IsLimitDiagram q) :
    IsLimitDiagram (q ≫ nerveMap F) := by
  let eI : (nerve I).op ≅ nerve Iᵒᵖ := (nerveOpIso I).symm
  let eC : (nerve C).op ≅ nerve Cᵒᵖ := (nerveOpIso C).symm
  let eD : (nerve D).op ≅ nerve Dᵒᵖ := (nerveOpIso D).symm
  have hNat : SSet.opFunctor.map (nerveMap F) ≫ eD.hom = eC.hom ≫ nerveMap F.op := by
    dsimp only [eC, eD]
    change SSet.opFunctor.map (nerveMap F) ≫ (nerveOpIso D).inv =
      (nerveOpIso C).inv ≫ nerveMap F.op
    rw [Iso.comp_inv_eq, Category.assoc, nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]
  rw [isLimitDiagram_iff_isColimitDiagram_opposite] at hq ⊢
  let q' : simplicialJoin (nerve Iᵒᵖ) (Δ[0] : SSet.{u}) ⟶ nerve Cᵒᵖ :=
    simplicialJoinBifunctor.map (eI.inv ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      oppositeLimitConeDiagram q ≫ eC.hom
  have hq' : IsColimitDiagram q' := by
    have h1 := (isColimitDiagram_iff_of_iso_target eC (oppositeLimitConeDiagram q)).1 hq
    exact (isColimitDiagram_iff_of_iso eI.symm (oppositeLimitConeDiagram q ≫ eC.hom)).1 h1
  let G : Iᵒᵖ ⥤ Cᵒᵖ :=
    (nerveFunctor.preimage
      (show nerve (Cat.of Iᵒᵖ) ⟶ nerve (Cat.of Cᵒᵖ) from
        simplicialJoinInl (nerve Iᵒᵖ) (Δ[0] : SSet.{u}) ≫ q')).toFunctor
  have hG : simplicialJoinInl (nerve Iᵒᵖ) (Δ[0] : SSet.{u}) ≫ q' = nerveMap G :=
    (nerveFunctor.map_preimage
      (show nerve (Cat.of Iᵒᵖ) ⟶ nerve (Cat.of Cᵒᵖ) from
        simplicialJoinInl (nerve Iᵒᵖ) (Δ[0] : SSet.{u}) ≫ q')).symm
  obtain ⟨c, hc⟩ := exists_cocone_of_nerveCone G q' hG
  rw [← hc, isColimitDiagram_nerveCoconeDiagram_iff] at hq'
  obtain ⟨hCol⟩ := hq'
  have : PreservesLimitsOfShape (Iᵒᵖ)ᵒᵖ F :=
    preservesLimitsOfShape_of_equiv (opOpEquivalence I).symm F
  have : PreservesColimitsOfShape Iᵒᵖ F.op := preservesColimitsOfShape_op Iᵒᵖ F
  have hCol' : Nonempty (IsColimit (F.op.mapCocone c)) := ⟨isColimitOfPreserves F.op hCol⟩
  have hqf' : IsColimitDiagram (q' ≫ nerveMap F.op) := by
    rw [← hc, nerveCoconeDiagram_postcomp, isColimitDiagram_nerveCoconeDiagram_iff]
    exact hCol'
  have hEq : q' ≫ nerveMap F.op =
      simplicialJoinBifunctor.map (eI.inv ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        oppositeLimitConeDiagram (q ≫ nerveMap F) ≫ eD.hom := by
    simp only [q', oppositeLimitConeDiagram, opFunctor.map_comp, Category.assoc, hNat]
  rw [hEq] at hqf'
  have h2 := (isColimitDiagram_iff_of_iso eI.symm
    (oppositeLimitConeDiagram (q ≫ nerveMap F) ≫ eD.hom)).2 hqf'
  exact (isColimitDiagram_iff_of_iso_target eD (oppositeLimitConeDiagram (q ≫ nerveMap F))).2 h2

/-- **Ordinary-category bridge:** any ordinary functor `F : C ⥤ D` between small categories
preserving finite products (`CategoryTheory.Limits.PreservesFiniteProducts F`) induces a
finite-product-preserving functor `nerveMap F : nerve C ⟶ nerve D` of ∞-categories. -/
theorem preservesFiniteProductDiagrams_nerveMap {C D : Type u} [SmallCategory C]
    [SmallCategory D] (F : C ⥤ D) [CategoryTheory.Limits.PreservesFiniteProducts F] :
    PreservesFiniteProductDiagrams (nerveMap F) := by
  intro A _ q hq
  let : Fintype A := Fintype.ofFinite A
  let e : Discrete (Fin (Fintype.card A)) ≌ Discrete A :=
    Discrete.equivalence (Fintype.equivFin A).symm
  have : PreservesLimitsOfShape (Discrete (Fin (Fintype.card A))) F := inferInstance
  have : PreservesLimitsOfShape (Discrete A) F := preservesLimitsOfShape_of_equiv e F
  exact isLimitDiagram_postcomp_nerveMap F q hq

set_option backward.isDefEq.respectTransparency false in
/-- **Ordinary-category bridge:** the nerve of any small category admitting finite products
(`CategoryTheory.Limits.HasFiniteProducts C`) admits finite products in the ∞-categorical sense
(`AdmitsFiniteProducts (nerve C)`). -/
theorem admitsFiniteProducts_nerve (C : Type u) [SmallCategory C]
    [CategoryTheory.Limits.HasFiniteProducts C] :
    AdmitsFiniteProducts (nerve C) := by
  intro A _ X
  let : Fintype A := Fintype.ofFinite A
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let e : Discrete (Fin (Fintype.card A)) ≌ Discrete A :=
    Discrete.equivalence (Fintype.equivFin A).symm
  have : HasLimitsOfShape (Discrete (Fin (Fintype.card A))) C := inferInstance
  have : HasLimitsOfShape (Discrete A) C := hasLimitsOfShape_of_equivalence e
  let G : Discrete A ⥤ C := Discrete.functor (fun a ↦ (X a).obj 0)
  have hG : discreteDiagram X = nerveMap G := by
    apply (cancel_epi (discreteNerveIsoCoproduct A).inv).1
    rw [discreteDiagram, Iso.inv_hom_id_assoc]
    apply Sigma.hom_ext
    intro a
    rw [Sigma.ι_comp_desc]
    have h1 : Sigma.ι (fun _ : A ↦ (Δ[0] : SSet.{u})) a ≫ (discreteNerveIsoCoproduct A).inv =
        discreteNerveVertex A a := by
      rw [Iso.comp_inv_eq, discreteNerveVertex_comp_hom]
    rw [← Category.assoc, h1]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    apply ComposableArrows.ext₀
    rfl
  let c : Cone G := limit.cone G
  have hc : IsLimit c := limit.isLimit G
  let eA : (nerve (Discrete A)).op ≅ nerve (Discrete A)ᵒᵖ := (nerveOpIso (Discrete A)).symm
  let eC : (nerve C).op ≅ nerve Cᵒᵖ := (nerveOpIso C).symm
  let qOp : simplicialJoin (nerve (Discrete A)).op (Δ[0] : SSet.{u}) ⟶ (nerve C).op :=
    simplicialJoinBifunctor.map (eA.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      nerveCoconeDiagram c.op ≫ eC.inv
  have hqOp_colim : IsColimitDiagram qOp := by
    have h1 : IsColimitDiagram (nerveCoconeDiagram c.op) :=
      (isColimitDiagram_nerveCoconeDiagram_iff c.op).2 ⟨hc.op⟩
    have h2 : IsColimitDiagram (nerveCoconeDiagram c.op ≫ eC.inv) :=
      (isColimitDiagram_iff_of_iso_target eC.symm _).1 h1
    exact (isColimitDiagram_iff_of_iso eA _).1 h2
  let q : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ nerve C :=
    (opFunctor.preimage ((simplicialLeftConeOpIso (nerve (Discrete A))).hom ≫ qOp))
  have hq_op : oppositeLimitConeDiagram q = qOp := by
    unfold oppositeLimitConeDiagram
    change (simplicialLeftConeOpIso _).inv ≫
      opFunctor.map (opFunctor.preimage ((simplicialLeftConeOpIso _).hom ≫ qOp)) = qOp
    rw [Functor.map_preimage, Iso.inv_hom_id_assoc]
  have hq_lim : IsLimitDiagram q := by
    rw [isLimitDiagram_iff_isColimitDiagram_opposite, hq_op]
    exact hqOp_colim
  have hq_inr : simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (Discrete A)) ≫ q = discreteDiagram X := by
    rw [hG]
    apply opFunctor.map_injective
    rw [opFunctor.map_comp]
    change opFunctor.map (simplicialLeftConeDiagram.app (nerve (Discrete A))) ≫
      opFunctor.map q = opFunctor.map (nerveMap G)
    rw [← simplicialLeftConeOpIso_inv_diagram]
    change simplicialRightConeDiagram.app (nerve (Discrete A)).op ≫
      oppositeLimitConeDiagram q = opFunctor.map (nerveMap G)
    rw [hq_op]
    dsimp only [qOp, eA, eC]
    rw [← Category.assoc]
    change (simplicialJoinInl (nerve (Discrete A)).op (Δ[0] : SSet.{u}) ≫
      simplicialJoinBifunctor.map ((nerveOpIso (Discrete A)).symm.hom ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
      nerveCoconeDiagram c.op ≫ (nerveOpIso C).symm.inv = _
    rw [simplicialJoinInl_naturality, Category.assoc,
      ← Category.assoc (simplicialJoinInl _ _), nerveCoconeDiagram_inl]
    change (nerveOpIso (Discrete A)).inv ≫ nerveMap G.op ≫ (nerveOpIso C).hom = _
    rw [nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]
  refine ⟨(simplicialOvercategoryVertexEquiv (discreteDiagram X)).symm ⟨q, hq_inr⟩, ?_⟩
  rw [IsProduct, isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
  exact hq_lim

/-! ### Section 3: Face-product characterization (HTT Proposition 7.2.2.4) -/

/-- The binary product span `U(S) ← U_n → U(T)` associated to a decomposition `[n] = S ∪ T` with
`S ∩ T = {s}` of a simplicial object `U` (HTT Proposition 7.2.2.4). -/
@[expose] def faceProductSpan {C : SSet.{u}} (U : SimplicialObjectIn C)
    {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s}) :
    simplicialJoin (Δ[0] : SSet.{u}) twoDiscrete.{u} ⟶ C :=
  productSpanOfSquare
    (faceSquareShapeIso.inv ≫ SimplicialObjectRestriction.faceSquareDiagram U S T s h)

/-- Postcomposition commutes with extracting the face-product spans of a simplicial object. -/
theorem faceProductSpan_comp {C D : SSet.{u}} (U : SimplicialObjectIn C) (f : C ⟶ D)
    {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s}) :
    faceProductSpan (U ≫ f) S T s h = faceProductSpan U S T s h ≫ f := by
  unfold faceProductSpan
  rw [SimplicialObjectRestriction.faceSquareDiagram_comp, ← Category.assoc, productSpanOfSquare_comp]

/-- The `(1, 1)`-vertex of the square `faceSquareShapeIso.inv ≫ faceSquareDiagram U S T s h` is
`U₀`. -/
private theorem faceSquare_corner_vertex {C : SSet.{u}} (U : SimplicialObjectIn C)
    {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s}) :
    (faceSquareShapeIso.inv ≫ SimplicialObjectRestriction.faceSquareDiagram U S T s h).app
        (op ⦋0⦌) (squareShapeVertex 1 1) =
      SSet.yonedaEquiv (U.degree 0) := by
  change (SimplicialObjectRestriction.faceSquareDiagram U S T s h).app (op ⦋0⦌)
      (faceSquareShapeIso.inv.app (op ⦋0⦌) (squareShapeVertex 1 1)) = _
  rw [faceSquareShapeIso_inv_squareShapeVertex_one_one,
    SimplicialObjectRestriction.faceSquareDiagram_corner,
    SimplicialObjectIn.yonedaEquiv_degree]

/-- **HTT Proposition 7.2.2.4.** A simplicial object `U` of an ∞-category `C` is a group object
if and only if `U₀` is final in `C` and for every decomposition `[n] = S ∪ T` with `S ∩ T = {s}`,
the span `faceProductSpan U S T s h` (`U(S) ← U_n → U(T)`) exhibits `U_n` as a binary product of
`U(S)` and `U(T)` in `C`. -/
theorem isGroupObject_iff_faceProductSpan {C : SSet.{u}} (U : SimplicialObjectIn C) :
    IsGroupObject U ↔
      IsFinal C (SSet.yonedaEquiv (U.degree 0)) ∧
      ∀ (n : ℕ) (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)),
        S ∪ T = Finset.univ → ∀ h : S ∩ T = {s},
          IsLimitDiagram (faceProductSpan U S T s h) := by
  rw [isGroupObject_iff, and_comm]
  refine and_congr_right fun hFin ↦ ?_
  refine forall_congr' fun n ↦ forall_congr' fun S ↦ forall_congr' fun T ↦
    forall_congr' fun s ↦ forall_congr' fun _ ↦ forall_congr' fun h ↦ ?_
  rw [isLimitDiagram_iff_isPullbackSquare]
  exact isPullbackSquare_iff_isLimitDiagram_productSpan_of_isFinal _
    (by rw [faceSquare_corner_vertex]; exact hFin)

/-- Any functor preserving final objects and binary products is left exact at every final object
of its domain. -/
theorem isLeftExactAt_of_isFinal {C D : SSet.{u}} {f : C ⟶ D}
    (hFin : PreservesFinalObjects f) (hBin : PreservesBinaryProducts f)
    {z : C _⦋0⦌} (hz : IsFinal C z) :
    IsLeftExactAt f z := by
  rw [isLeftExactAt_iff_isPullbackSquare]
  intro σ hσ hCorner
  have hσFin : IsFinal C (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) := hCorner.symm ▸ hz
  have hProd : IsLimitDiagram (productSpanOfSquare σ) :=
    (isPullbackSquare_iff_isLimitDiagram_productSpan_of_isFinal σ hσFin).1 hσ
  have hProd' : IsLimitDiagram (productSpanOfSquare (σ ≫ f)) := by
    rw [productSpanOfSquare_comp]
    exact hBin _ hProd
  have hσFin' : IsFinal D ((σ ≫ f).app (op ⦋0⦌) (squareShapeVertex 1 1)) := by
    change IsFinal D (f.app (op ⦋0⦌) (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)))
    exact hFin _ hσFin
  exact (isPullbackSquare_iff_isLimitDiagram_productSpan_of_isFinal (σ ≫ f) hσFin').2 hProd'

/-! ### Section 4: HTT Corollary 7.2.2.5 -/

/-- **HTT Corollary 7.2.2.5 (binary-product form).** If `f : C ⟶ D` preserves final objects and
binary products, then postcomposition with `f` carries every group object of `C` to a group
object of `D`. -/
theorem IsGroupObject.comp_of_preservesFinalObjects_and_binaryProducts {C D : SSet.{u}}
    {U : SimplicialObjectIn C} (hU : IsGroupObject U) {f : C ⟶ D}
    (hFin : PreservesFinalObjects f) (hBin : PreservesBinaryProducts f) :
    IsGroupObject (U ≫ f) :=
  hU.comp_of_isLeftExactAt (isLeftExactAt_of_isFinal hFin hBin hU.2) (hFin _ hU.2)

/-- **HTT Corollary 7.2.2.5.** If `f : C ⟶ D` preserves finite products, then postcomposition with
`f` carries every group object of `C` to a group object of `D`. -/
theorem IsGroupObject.comp_of_preservesFiniteProductDiagrams {C D : SSet.{u}}
    {U : SimplicialObjectIn C} (hU : IsGroupObject U) {f : C ⟶ D}
    (hf : PreservesFiniteProductDiagrams f) :
    IsGroupObject (U ≫ f) :=
  hU.comp_of_preservesFinalObjects_and_binaryProducts hf.preservesFinalObjects
    hf.preservesBinaryProducts

/-- **HTT Corollary 7.2.2.5 (on `C^{Δᵒᵖ} ⟶ D^{Δᵒᵖ}`).** If `f : C ⟶ D` preserves finite products,
then the induced functor `(ihom (simplexCategoryNerve.{u}).op).map f : C^{Δᵒᵖ} ⟶ D^{Δᵒᵖ}` carries
every vertex of `groupObjects C` into `groupObjects D`. -/
theorem mem_groupObjects_postcomp_of_preservesFiniteProductDiagrams {C D : SSet.{u}}
    {f : C ⟶ D} (hf : PreservesFiniteProductDiagrams f)
    {x : (simplicialObjectCategory C) _⦋0⦌} (hx : x ∈ (groupObjects C).obj (op ⦋0⦌)) :
    ((ihom (simplexCategoryNerve.{u}).op).map f).app (op ⦋0⦌) x ∈
      (groupObjects D).obj (op ⦋0⦌) := by
  rw [mem_groupObjects_obj_zero_iff] at hx ⊢
  have hcomp : simplicialObjectVertexEquiv D
      (((ihom (simplexCategoryNerve.{u}).op).map f).app (op ⦋0⦌) x) =
      simplicialObjectVertexEquiv C x ≫ f := by
    have hy : SSet.yonedaEquiv.symm
        (((ihom (simplexCategoryNerve.{u}).op).map f).app (op ⦋0⦌) x) =
        SSet.yonedaEquiv.symm x ≫ (ihom (simplexCategoryNerve.{u}).op).map f := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    dsimp only [simplicialObjectVertexEquiv, Equiv.coe_fn_mk]
    rw [hy, MonoidalClosed.uncurry_natural_right, Category.assoc]
  rw [hcomp]
  exact hx.comp_of_preservesFiniteProductDiagrams hf

/-- **HTT Corollary 7.2.2.5 (subcomplex factorization).** For any finite-product-preserving
functor `f : C ⟶ D`, the restriction of `C^{Δᵒᵖ} ⟶ D^{Δᵒᵖ}` to `groupObjects C` factors through
`groupObjects D`. -/
theorem range_groupObjects_postcomp_le {C D : SSet.{u}} {f : C ⟶ D}
    (hf : PreservesFiniteProductDiagrams f) :
    Subcomplex.range ((groupObjects C).ι ≫ (ihom (simplexCategoryNerve.{u}).op).map f) ≤
      groupObjects D := by
  apply range_le_fullSubcategory_of_vertices
  intro x
  exact (mem_groupObjects_obj_zero_iff _).1
    (mem_groupObjects_postcomp_of_preservesFiniteProductDiagrams hf x.property)

/-- **HTT Corollary 7.2.2.5 (induced functor on `Grp`).** The functor
`groupObjects C ⟶ groupObjects D` induced by a finite-product-preserving functor `f : C ⟶ D`. -/
def groupObjectsMapOfPreservesFiniteProducts {C D : SSet.{u}} (f : C ⟶ D)
    (hf : PreservesFiniteProductDiagrams f) :
    (groupObjects C : SSet.{u}) ⟶ (groupObjects D : SSet.{u}) :=
  groupObjectsMap f (fun _ hU ↦ hU.comp_of_preservesFiniteProductDiagrams hf)

@[reassoc (attr := simp)]
theorem groupObjectsMapOfPreservesFiniteProducts_ι {C D : SSet.{u}} (f : C ⟶ D)
    (hf : PreservesFiniteProductDiagrams f) :
    groupObjectsMapOfPreservesFiniteProducts f hf ≫ (groupObjects D).ι =
      (groupObjects C).ι ≫ (ihom (simplexCategoryNerve.{u}).op).map f :=
  groupObjectsMap_ι _ _

end

end HigherToposTheory
