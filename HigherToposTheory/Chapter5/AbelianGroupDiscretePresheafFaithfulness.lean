module

public import HigherToposTheory.Chapter1.DiscreteSpaces
public import HigherToposTheory.Chapter4.FullSubcategoryFactorization
public import HigherToposTheory.Chapter2.InnerFibrationsJoyal
public import HigherToposTheory.Chapter5.AbelianGroupInfinityIndComparison
public import HigherToposTheory.Chapter6.OrdinarySimplicialObjects
import all HigherToposTheory.Chapter2.OrdinaryNerveRightMapping
import all HigherToposTheory.Chapter4.CategoricalIntervals
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import all HigherToposTheory.Chapter5.AbelianGroupIndCompletion
import all HigherToposTheory.Chapter5.AbelianGroupInfinityIndComparison

/-!
# Discrete mapping objects for the abelian-group Ind comparison

The discrete spaces used to compare the ordinary restricted Yoneda presheaves with
space-valued presheaves have constant enriched Homs. The comparison below uses evaluation
on the actual constant Kan complexes.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory CartesianMonoidalCategory
  MonoidalCategory MonoidalClosed Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev discreteSSet (A : Type u) : SSet.{u} :=
  (SimplicialObject.const (Type u)).obj A

private def discreteEvaluation (A B : Type u) :
    discreteSSet A ⊗ discreteSSet (A → B) ⟶ discreteSSet B where
  app _ := ↾fun p ↦ p.2 p.1
  naturality _ _ _ := rfl

/-- The canonical simplicial map from the constant function set to the actual
Kan-complex enrichment Hom. It is adjoint to pointwise evaluation. -/
def discreteKanHomComparison (A B : Type u) :
    (SimplicialObject.const (Type u)).obj (A → B) ⟶
      (discreteKan A ⟶[SSet.{u}] discreteKan B) :=
  curry (discreteEvaluation A B)

private theorem discreteKanHomComparison_simplex (A B : Type u) (n : SimplexCategory)
    (f : A → B) :
    functorSimplicialSetSimplexEquiv (discreteSSet A) (discreteSSet B) n
        ((discreteKanHomComparison A B).app (op n) f) =
      fst _ _ ≫ (SimplicialObject.const (Type u)).map (↾f) := by
  let k : discreteSSet (A → B) ⟶ (ihom (discreteSSet A)).obj (discreteSSet B) :=
    discreteKanHomComparison A B
  change uncurry (SSet.yonedaEquiv.symm (k.app (op n) f)) = _
  have hy : SSet.yonedaEquiv.symm (k.app (op n) f) =
      (SSet.yonedaEquiv.symm f : SSet.stdSimplex.obj n ⟶ discreteSSet (A → B)) ≫ k := by
    ext m s
    exact ConcreteCategory.congr_hom (k.naturality (SSet.stdSimplex.objEquiv s).op) f
  rw [hy, uncurry_natural_left]
  change _ ◁ _ ≫ uncurry (curry (discreteEvaluation A B)) = _
  rw [uncurry_curry]
  ext m p
  rfl

private theorem discreteKanHomComparison_bijective (A B : Type u) (n : SimplexCategory) :
    Function.Bijective ((discreteKanHomComparison A B).app (op n)) := by
  let e := functorSimplicialSetSimplexEquiv (discreteSSet A) (discreteSSet B) n
  let t : (SSet.stdSimplex.{u}.obj n).obj (op n) := SSet.stdSimplex.objEquiv.symm (𝟙 n)
  constructor
  · intro f g h
    change (discreteKanHomComparison A B).app (op n) f =
      (discreteKanHomComparison A B).app (op n) g at h
    have h' := congrArg e h
    dsimp only [e] at h'
    rw [discreteKanHomComparison_simplex, discreteKanHomComparison_simplex] at h'
    funext a
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h' (op n))
      (show (discreteSSet A ⊗ SSet.stdSimplex.obj n).obj (op n) from (a, t))
  · intro x
    let q := e x
    refine ⟨fun a ↦ q.app (op n) (a, t), e.injective ?_⟩
    change functorSimplicialSetSimplexEquiv _ _ n
      ((discreteKanHomComparison A B).app (op n) (fun a ↦ q.app (op n) (a, t))) = q
    rw [discreteKanHomComparison_simplex]
    ext m p
    obtain ⟨a, s⟩ := p
    change q.app (op n) (a, t) = q.app m (a, s)
    let δ := (SSet.stdSimplex.objEquiv s).op
    have h := ConcreteCategory.congr_hom (q.naturality δ)
      (show (discreteSSet A ⊗ SSet.stdSimplex.obj n).obj (op n) from (a, t))
    change q.app m (a, (SSet.stdSimplex.obj n).map δ t) = q.app (op n) (a, t) at h
    have hs : (SSet.stdSimplex.obj n).map δ t = s := by
      rw [SSet.stdSimplex.map_objEquiv_symm, Category.comp_id]
      exact SSet.stdSimplex.objEquiv.symm_apply_apply s
    rw [hs] at h
    exact h.symm

instance (A B : Type u) : IsIso (discreteKanHomComparison A B) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  exact (isIso_iff_bijective _).2 (discreteKanHomComparison_bijective A B n.unop)

/-- The enriched Hom between actual discrete Kan complexes is the constant
simplicial set of functions, with forward map induced by evaluation. -/
def discreteKanHomIso (A B : Type u) :
    (SimplicialObject.const (Type u)).obj (A → B) ≅
      (discreteKan A ⟶[SSet.{u}] discreteKan B) :=
  asIso (discreteKanHomComparison A B)

/-- The evaluation comparison sends a constant function to its actual enriched
point, using the Cartesian tensor unit of simplicial sets. -/
theorem discreteKanHomIso_unit {A B : Type u} (f : A ⟶ B) :
    (SSet.const (X := 𝟙_ SSet.{u})
      (Y := (SimplicialObject.const (Type u)).obj (A → B)) (show A → B from f)) ≫
      (discreteKanHomIso A B).hom = eHomEquiv SSet.{u} (discreteKanFunctor.map f) := by
  change _ ≫ curry (discreteEvaluation A B) =
    curry ((ρ_ (discreteSSet A)).hom ≫ (SimplicialObject.const (Type u)).map f)
  rw [← curry_natural_left, CartesianMonoidalCategory.rightUnitor_hom]
  ext n x
  rfl

/-- On the literal endpoint path the edge comparison gives the function as a
constant point of the actual enriched Hom. -/
theorem discreteSpaces_edge_endpoint_homIso {A B : Type u} (f : A ⟶ B) :
    SSet.const (nerveEquiv.symm
      (thickeningEndpointPath (ULift.up (0 : Fin 2) : ULift.{u} (Fin 2)) (ULift.up 1) (by decide))) ≫
      (discreteSpaces.{u}.app (op ⦋1⦌) (ComposableArrows.mk₁ f)).map
        (SimplicialThickening.mk (ULift.up 0)) (SimplicialThickening.mk (ULift.up 1)) =
      (SSet.const (X := 𝟙_ SSet.{u})
        (Y := (SimplicialObject.const (Type u)).obj (A → B)) (show A → B from f)) ≫
          (discreteKanHomIso A B).hom := by
  rw [discreteKanHomIso_unit, discreteSpaces_edge_endpoint]

private def intervalChain (n : ℕ) : Fin (n + 1) ⥤
    SimplicialThickening (ULift.{u} (Fin (n + 1))) where
  obj i := ⟨⟨i⟩⟩
  map {i j} f := {
    I := Set.Icc (ULift.up i) (ULift.up j)
    left := ⟨le_rfl, (leOfHom f : i ≤ j)⟩
    right := ⟨(leOfHom f : i ≤ j), le_rfl⟩
    left_le _ h := h.1
    le_right _ h := h.2 }
  map_id i := by
    apply SimplicialThickening.Path.ext
    exact Set.Icc_self _
  map_comp {i j k} f g := by
    apply SimplicialThickening.Path.ext
    ext x
    change (i ≤ x.down ∧ x.down ≤ k) ↔
      (i ≤ x.down ∧ x.down ≤ j) ∨ (j ≤ x.down ∧ x.down ≤ k)
    have hij := leOfHom f
    have hjk := leOfHom g
    exact ⟨fun h ↦ (le_total x.down j).elim (fun h' ↦ Or.inl ⟨h.1, h'⟩)
      (fun h' ↦ Or.inr ⟨h', h.2⟩), fun h ↦ h.elim
      (fun h' ↦ ⟨h'.1, h'.2.trans hjk⟩) (fun h' ↦ ⟨hij.trans h'.1, h'.2⟩)⟩

private theorem const_of_interval {J : Type u} [LinearOrder J]
    (i j : SimplicialThickening J) (p : i ⟶ j)
    (hp : ∀ q : i ⟶ j, q.I ⊆ p.I) {T : Type u}
    (k : (i ⟶[SSet.{u}] j) ⟶ discreteSSet T) :
    k = toUnit _ ≫ SSet.const (k.app (op ⦋0⦌) (nerveEquiv.symm p)) := by
  ext d x
  change k.app d x = k.app (op ⦋0⦌) (ComposableArrows.mk₀ p)
  let v : ⦋0⦌ ⟶ d.unop := SimplexCategory.const _ _ 0
  let q : i ⟶ j := x.obj 0
  have hq : k.app (op ⦋0⦌) (ComposableArrows.mk₀ q) = k.app d x := by
    exact ConcreteCategory.congr_hom (k.naturality v.op) x
  let e : q ⟶ p := ⟨⟨⟨hp q⟩⟩⟩
  let a : (i ⟶[SSet.{u}] j).obj (op ⦋1⦌) := ComposableArrows.mk₁ e
  have h₀ : k.app (op ⦋0⦌) (ComposableArrows.mk₀ q) = k.app (op ⦋1⦌) a :=
    ConcreteCategory.congr_hom (k.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) a
  have h₁ : k.app (op ⦋0⦌) (ComposableArrows.mk₀ p) = k.app (op ⦋1⦌) a :=
    ConcreteCategory.congr_hom (k.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) a
  exact hq.symm.trans (h₀.trans h₁.symm)

private def discreteKanFullyFaithful : discreteKanFunctor.{u}.FullyFaithful := by
  refine {
    preimage := fun f ↦ f.hom.app (op ⦋0⦌)
    map_preimage := ?_
    preimage_map := fun _ ↦ rfl }
  intro A B f
  apply ObjectProperty.hom_ext _
  ext d x
  obtain ⟨d⟩ := d
  change (f.hom.app (op ⦋0⦌)) x = (f.hom.app (op d)) x
  have h := f.hom.naturality (SimplexCategory.const ⦋0⦌ d 0).op
  change (𝟙 A) ≫ f.hom.app (op ⦋0⦌) = f.hom.app (op d) ≫ 𝟙 B at h
  have left : (𝟙 A) ≫ f.hom.app (op ⦋0⦌) = f.hom.app (op ⦋0⦌) := Category.id_comp _
  have right : f.hom.app (op d) ≫ 𝟙 B = f.hom.app (op d) := Category.comp_id _
  exact ConcreteCategory.congr_hom (left.symm.trans (h.trans right)) x

private abbrev OrdinalThickening (n : ℕ) := SimplicialThickening (ULift.{u} (Fin (n + 1)))

private def intervalOrdinaryChain {n : ℕ}
    (F : EnrichedFunctor SSet.{u} (OrdinalThickening.{u} n) KanCat.{u}) :
    ComposableArrows KanCat.{u} n :=
  intervalChain n ⋙ ForgetEnrichment.equivInverse SSet.{u} _ ⋙
    F.forget ⋙ ForgetEnrichment.equivFunctor SSet.{u} _

private theorem intervalOrdinaryChain_map {n : ℕ}
    (F : EnrichedFunctor SSet.{u} (OrdinalThickening.{u} n) KanCat.{u})
    {i j : Fin (n + 1)} (f : i ⟶ j) :
    eHomEquiv SSet.{u} ((intervalOrdinaryChain F).map f) =
      SSet.const (nerveEquiv.symm ((intervalChain n).map f)) ≫
        F.map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ := by
  let e := eHomEquiv SSet.{u} (X := F.obj ⟨⟨i⟩⟩) (Y := F.obj ⟨⟨j⟩⟩)
  exact e.apply_symm_apply _

private theorem discrete_hom_map {n : ℕ}
    (F : EnrichedFunctor SSet.{u} (OrdinalThickening.{u} n) KanCat.{u})
    (i j : OrdinalThickening.{u} n) (h : i.as.down ≤ j.as.down)
    (A B : Type u) (hi : F.obj i = discreteKan A) (hj : F.obj j = discreteKan B) :
    F.map i j = toUnit _ ≫ eHomEquiv SSet.{u}
      ((intervalOrdinaryChain F).map (homOfLE h)) := by
  let p := (intervalChain n).map (homOfLE h)
  let K := F.obj i ⟶[SSet.{u}] F.obj j
  let e : discreteSSet (A → B) ≅ K :=
    discreteKanHomIso A B ≪≫ eqToIso (by dsimp only [K]; rw [hi, hj])
  have hk := const_of_interval i j p (fun q x hx ↦ ⟨q.left_le x hx, q.le_right x hx⟩)
    (F.map i j ≫ e.inv)
  rw [intervalOrdinaryChain_map F]
  apply (cancel_mono e.inv).mp
  let v : (i ⟶[SSet.{u}] j) _⦋0⦌ := nerveEquiv.symm p
  change F.map i j ≫ e.inv =
    (toUnit _ ≫ SSet.const (X := 𝟙_ SSet.{u}) v ≫ F.map i j) ≫ e.inv
  exact hk.trans ((congrArg (fun m : 𝟙_ SSet.{u} ⟶ discreteSSet (A → B) ↦ toUnit _ ≫ m)
    (SSet.const_comp (X := 𝟙_ SSet.{u}) v (F.map i j ≫ e.inv))).symm.trans
    (by simp only [Category.assoc]))

private theorem ordinaryChainSimplex_interval {n : ℕ}
    (F : EnrichedFunctor SSet.{u} (OrdinalThickening.{u} n) KanCat.{u})
    (hF : ∀ i, ∃ A : Type u, F.obj i = discreteKan A) :
    ordinaryChainSimplex (intervalOrdinaryChain F) = F := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun i j ↦ ?_
  change (ordinaryChainSimplex (intervalOrdinaryChain F)).map i j ≫ 𝟙 _ = F.map i j
  rw [Category.comp_id]
  by_cases h : i.as.down ≤ j.as.down
  · obtain ⟨A, hi⟩ := hF i
    obtain ⟨B, hj⟩ := hF j
    rw [ordinaryChainSimplex_map _ _ _ h, discrete_hom_map F i j h A B hi hj]
  · exact (simplicialThickening_isInitial_of_lt i j (lt_of_not_ge h)).hom_ext _ _

private theorem intervalOrdinaryChain_ordinary {n : ℕ} (c : ComposableArrows KanCat.{u} n) :
    intervalOrdinaryChain (ordinaryChainSimplex c) = c := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro i j f
  change (intervalOrdinaryChain (ordinaryChainSimplex c)).map f = 𝟙 _ ≫ c.map f ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  apply (eHomEquiv SSet.{u}).injective
  rw [intervalOrdinaryChain_map, ordinaryChainSimplex_map _ _ _ (leOfHom f)]
  let v : ((intervalChain n).obj i ⟶[SSet.{u}] (intervalChain n).obj j) _⦋0⦌ :=
    nerveEquiv.symm ((intervalChain n).map f)
  change SSet.const (X := 𝟙_ SSet.{u}) v ≫ toUnit _ ≫ eHomEquiv SSet.{u} (c.map f) = _
  rw [comp_toUnit_assoc, toUnit_unit, Category.id_comp]
  rfl

private theorem discreteKan_injective : Function.Injective (discreteKan.{u}) := by
  intro A B h
  exact congrArg (fun X : KanCat.{u} ↦ X.obj.obj (op ⦋0⦌)) h

private def liftDiscreteChain {n : ℕ} (d : ComposableArrows KanCat.{u} n)
    (A : Fin (n + 1) → Type u) (h : ∀ i, discreteKanFunctor.obj (A i) = d.obj i) :
    ComposableArrows (Type u) n where
  obj := A
  map f := discreteKanFullyFaithful.preimage (eqToHom (h _) ≫ d.map f ≫ eqToHom (h _).symm)
  map_id i := by
    apply discreteKanFullyFaithful.map_injective
    simp
  map_comp f g := by
    apply discreteKanFullyFaithful.map_injective
    simp [discreteKanFullyFaithful.map_preimage, Category.assoc]

private theorem liftDiscreteChain_comp {n : ℕ} (d : ComposableArrows KanCat.{u} n)
    (A : Fin (n + 1) → Type u) (h : ∀ i, discreteKanFunctor.obj (A i) = d.obj i) :
    liftDiscreteChain d A h ⋙ discreteKanFunctor = d := by
  refine CategoryTheory.Functor.ext h ?_
  intro i j f
  change discreteKanFunctor.map (discreteKanFullyFaithful.preimage
    (eqToHom (h i) ≫ d.map f ≫ eqToHom (h j).symm)) = _
  exact discreteKanFullyFaithful.map_preimage _

/-- An enriched simplex of spaces whose vertices are literal discrete Kan complexes
comes from an ordinary chain of types and functions. -/
theorem discreteSpaces_reconstruct_simplex {n : ℕ} (F : spaces.{u}.obj (op ⦋n⦌))
    (hF : ∀ i, ∃ A : Type u, F.obj i = discreteKan A) :
    ∃ c : ComposableArrows (Type u) n, discreteSpaces.{u}.app (op ⦋n⦌) c = F := by
  choose A h using hF
  let d := intervalOrdinaryChain F
  have hd (i : Fin (n + 1)) : discreteKanFunctor.obj (A ⟨⟨i⟩⟩) = d.obj i := (h _).symm
  refine ⟨liftDiscreteChain d (fun i ↦ A ⟨⟨i⟩⟩) hd, ?_⟩
  change ordinaryChainSimplex (liftDiscreteChain d _ hd ⋙ discreteKanFunctor) = F
  rw [liftDiscreteChain_comp]
  exact ordinaryChainSimplex_interval F (fun i ↦ ⟨A i, h i⟩)

/-- The discrete-spaces map is injective on actual simplices, not just on
isomorphism classes of vertices. -/
theorem discreteSpaces_app_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective (discreteSpaces.{u}.app d) := by
  obtain ⟨⟨n⟩⟩ := d
  intro x y h
  change ComposableArrows (Type u) n at x y
  change ordinaryChainSimplex (x ⋙ discreteKanFunctor) =
    ordinaryChainSimplex (y ⋙ discreteKanFunctor) at h
  have h' : x ⋙ discreteKanFunctor = y ⋙ discreteKanFunctor := by
    have w := congrArg intervalOrdinaryChain h
    simpa only [intervalOrdinaryChain_ordinary] using w
  have hobj (i : Fin (n + 1)) : x.obj i = y.obj i :=
    discreteKan_injective (CategoryTheory.Functor.congr_obj h' i)
  refine CategoryTheory.Functor.ext hobj ?_
  intro i j f
  apply discreteKanFullyFaithful.map_injective
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map]
  exact CategoryTheory.Functor.congr_hom h' f

private theorem spaces_vertex_restrict {n : ℕ} (F : spaces.{u}.obj (op ⦋n⦌))
    (i : OrdinalThickening.{u} n) :
    spaces.vertexEquiv (spaces.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i.as.down).op F) =
      F.obj i := rfl

private theorem discreteSpaces_toFullVertexImage_app_val (d : SimplexCategoryᵒᵖ)
    (x : (nerve (Type u)).obj d) :
    ((toFullVertexImage discreteSpaces.{u}).app d x).val = discreteSpaces.{u}.app d x := by
  have h := NatTrans.congr_app (toFullVertexImage_ι discreteSpaces.{u}) d
  rw [NatTrans.comp_app] at h
  exact ConcreteCategory.congr_hom h x

/-- The discrete-spaces map is surjective in every degree onto the full
subcategory on its strict image vertices. -/
theorem discreteSpaces_toFullVertexImage_app_surjective (d : SimplexCategoryᵒᵖ) :
    Function.Surjective ((toFullVertexImage discreteSpaces.{u}).app d) := by
  obtain ⟨⟨n⟩⟩ := d
  intro F
  have hF (i : OrdinalThickening.{u} n) : ∃ A : Type u, F.val.obj i = discreteKan A := by
    let v := SimplexCategory.const ⦋0⦌ ⦋n⦌ i.as.down
    obtain ⟨x, hx⟩ := F.property v
    change discreteSpaces.{u}.app (op ⦋0⦌) x = spaces.{u}.map v.op F.val at hx
    obtain ⟨A, rfl⟩ := nerveEquiv.symm.surjective x
    rw [discreteSpaces_vertex] at hx
    have h := congrArg spaces.vertexEquiv hx
    rw [spaces.vertexEquiv_ofKan, spaces_vertex_restrict] at h
    exact ⟨A, h.symm⟩
  obtain ⟨c, hc⟩ := discreteSpaces_reconstruct_simplex F.val hF
  let x : (nerve (Type u)).obj (op ⦋n⦌) := c
  exact ⟨x, Subtype.ext ((discreteSpaces_toFullVertexImage_app_val _ x).trans hc)⟩

/-- The canonical factorization of discrete spaces through their full strict
vertex image is an isomorphism of simplicial sets. -/
instance discreteSpaces_toFullVertexImage_isIso : IsIso (toFullVertexImage discreteSpaces.{u}) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  apply (isIso_iff_bijective _).2
  refine ⟨?_, discreteSpaces_toFullVertexImage_app_surjective d⟩
  intro x y h
  apply discreteSpaces_app_injective d
  simpa only [discreteSpaces_toFullVertexImage_app_val] using congrArg Subtype.val h

/-- The actual simplicial map from types to spaces is fully faithful. -/
theorem discreteSpaces_isFullyFaithful : SimplicialMap.IsFullyFaithful discreteSpaces.{u} :=
  (isCategoricalEquivalence_toFullVertexImage_iff discreteSpaces.{u}).mp
    (.of_isIso (toFullVertexImage discreteSpaces.{u}))

/-- A simplex of the functor simplicial set lifts through a full subcategory
if each of its vertex functors lifts. -/
theorem ihom_fullSubcategory_lift_simplex {B K : SSet.{u}}
    (P : ObjectProperty B.HomotopyCategory) (n : SimplexCategory)
    (x : ((ihom K).obj B).obj (op n))
    (hx : ∀ v : ⦋0⦌ ⟶ n, ((ihom K).obj B).map v.op x ∈
      Set.range (((ihom K).map (fullSubcategory B P).ι).app (op ⦋0⦌))) :
    x ∈ Set.range (((ihom K).map (fullSubcategory B P).ι).app (op n)) := by
  let F := fullSubcategory B P
  let q : SSet.stdSimplex.obj n ⟶ (ihom K).obj B := SSet.yonedaEquiv.symm x
  have hq : SSet.Subcomplex.range (uncurry q) ≤ F := by
    apply range_le_fullSubcategory_of_vertices P (uncurry q)
    intro w
    obtain ⟨a, b⟩ := w
    let v : ⦋0⦌ ⟶ n := SSet.stdSimplex.objEquiv b
    obtain ⟨y, hy⟩ := hx v
    let r : SSet.stdSimplex.obj ⦋0⦌ ⟶ (ihom K).obj (F : SSet.{u}) :=
      SSet.yonedaEquiv.symm y
    have h : SSet.stdSimplex.map v ≫ q = r ≫ (ihom K).map F.ι := by
      change SSet.stdSimplex.map v ≫ SSet.yonedaEquiv.symm x =
        SSet.yonedaEquiv.symm y ≫ (ihom K).map (fullSubcategory B P).ι
      rw [SSet.yonedaEquiv_symm_naturality_left, ← hy]
      exact SSet.yonedaEquiv_symm_comp y ((ihom K).map (fullSubcategory B P).ι)
    have hu := congrArg uncurry h
    rw [uncurry_natural_left, uncurry_natural_right] at hu
    let t : (SSet.stdSimplex.{u}.obj ⦋0⦌).obj (op ⦋0⦌) :=
      SSet.stdSimplex.objEquiv.symm (𝟙 _)
    have ht : (SSet.stdSimplex.map v).app (op ⦋0⦌) t = b := by
      change SSet.stdSimplex.objEquiv.symm (𝟙 _ ≫ v) = b
      rw [Category.id_comp, Equiv.symm_apply_apply]
    have hw := ConcreteCategory.congr_hom (NatTrans.congr_app hu (op ⦋0⦌))
      (show (K ⊗ SSet.stdSimplex.obj ⦋0⦌).obj (op ⦋0⦌) from (a, t))
    change (uncurry q).app (op ⦋0⦌) (a, (SSet.stdSimplex.map v).app _ t) =
      ((uncurry r).app (op ⦋0⦌) (a, t)).val at hw
    rw [ht] at hw
    rw [hw]
    exact (mem_fullSubcategory_obj_zero P _).1 ((uncurry r).app (op ⦋0⦌) (a, t)).property
  let l := SSet.Subcomplex.lift (uncurry q) hq
  have hl : curry l ≫ (ihom K).map F.ι = q := by
    rw [← curry_natural_right, SSet.Subcomplex.lift_ι, curry_uncurry]
  refine ⟨SSet.yonedaEquiv (curry l), ?_⟩
  rw [← SSet.yonedaEquiv_comp, hl, Equiv.apply_symm_apply]

/-- Postcomposition by a full-subcategory inclusion, even when presented
using an isomorphic source, is an isomorphism onto its strict full vertex image. -/
theorem ihom_comp_fullSubcategory_toFullVertexImage_isIso {A B K : SSet.{u}}
    (P : ObjectProperty B.HomotopyCategory)
    (e : A ⟶ (fullSubcategory B P : SSet.{u})) [IsIso e] :
    IsIso (toFullVertexImage ((ihom K).map (e ≫ (fullSubcategory B P).ι))) := by
  let i := (fullSubcategory B P).ι
  let j := (ihom K).map (e ≫ i)
  have hj : Mono j := by
    dsimp only [j]
    infer_instance
  have hval (d : SimplexCategoryᵒᵖ) (x : ((ihom K).obj A).obj d) :
      ((toFullVertexImage j).app d x).val = j.app d x := by
    have h := NatTrans.congr_app (toFullVertexImage_ι j) d
    rw [NatTrans.comp_app] at h
    exact ConcreteCategory.congr_hom h x
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  apply (isIso_iff_bijective _).2
  constructor
  · intro x y h
    apply (mono_iff_injective (j.app d)).1 ((NatTrans.mono_iff_mono_app j).1 hj d)
    exact (hval d x).symm.trans ((congrArg Subtype.val h).trans (hval d y))
  · obtain ⟨n⟩ := d
    intro x
    have hx (v : ⦋0⦌ ⟶ n) : ((ihom K).obj B).map v.op x.val ∈
        Set.range (((ihom K).map i).app (op ⦋0⦌)) := by
      obtain ⟨y, hy⟩ := x.property v
      exact ⟨((ihom K).map e).app _ y, by
        change j.app _ y = ((ihom K).obj B).map v.op x.val at hy
        simpa only [j, Functor.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply]
          using hy⟩
    obtain ⟨y, hy⟩ := ihom_fullSubcategory_lift_simplex P n x.val hx
    obtain ⟨z, hz⟩ := (isIso_iff_bijective (((ihom K).map e).app (op n))).1
      (by infer_instance) |>.2 y
    refine ⟨z, Subtype.ext ((hval _ _).trans ?_)⟩
    have hc : j.app (op n) z = ((ihom K).map i).app (op n) (((ihom K).map e).app (op n) z) := by
      simp only [j, Functor.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply]
    exact hc.trans ((congrArg (((ihom K).map i).app (op n)) hz).trans hy)

/-- Postcomposition by the actual discrete-spaces map is fully faithful for
any indexing simplicial set in the presheaf universe. -/
theorem discreteSpaces_postcomp_isFullyFaithful (K : SSet.{u + 1}) :
    SimplicialMap.IsFullyFaithful ((ihom K).map discreteSpaces.{u}) := by
  let := quasicategory_ihom K (nerve (Type u))
  let := quasicategory_ihom K spaces.{u}
  apply (isCategoricalEquivalence_toFullVertexImage_iff _).mp
  rw [← toFullVertexImage_ι discreteSpaces.{u}]
  let := ihom_comp_fullSubcategory_toFullVertexImage_isIso
    (K := K) _ (toFullVertexImage discreteSpaces.{u})
  exact .of_isIso _

namespace AbelianGroupInfinityIndComparison

open SSet

/-- Ordinary restricted Yoneda, on the same source and opposite indexing
category as `homEvaluation`. -/
def ordinaryRestrictedYoneda : FiniteLoopIndObstruction.Ab ⥤ AsSmall.{1} FGᵒᵖ ⥤ Type :=
  AsSmall.down ⋙ Presheaf.restrictedYoneda inclusion ⋙
    ((AsSmall.equiv (C := FGᵒᵖ)).congrLeft (E := Type)).functor

/-- Density of the inclusion survives passage to the finitely generated
representative model and gives full faithfulness on the actual presheaves. -/
def ordinaryRestrictedYonedaFullyFaithful : ordinaryRestrictedYoneda.FullyFaithful := by
  letI := AbelianGroupIndCompletion.inclusion_dense ℤ
  letI : inclusion.IsDense := inferInstanceAs
    (FGModuleRepr.embed ℤ ⋙ AbelianGroupIndCompletion.inclusion ℤ).IsDense
  unfold ordinaryRestrictedYoneda
  exact (AsSmall.equiv (C := ModuleCat.{0} ℤ)).symm.fullyFaithfulFunctor.comp
    ((Functor.FullyFaithful.ofFullyFaithful (Presheaf.restrictedYoneda inclusion)).comp
      ((AsSmall.equiv (C := FGᵒᵖ)).congrLeft (E := Type)).fullyFaithfulFunctor)

/-- Raise the morphism universe of the value category so that the ordinary
nerve functor-category comparison applies in `SSet.{1}`. -/
def raisedOrdinaryRestrictedYoneda :
    FiniteLoopIndObstruction.Ab ⥤ AsSmall.{1} FGᵒᵖ ⥤ AsSmall.{1} (Type 0) :=
  ordinaryRestrictedYoneda ⋙ ((AsSmall.equiv (C := Type 0)).congrRight
    (E := AsSmall.{1} FGᵒᵖ)).functor

/-- Raising the values uses an ordinary equivalence of functor categories. -/
def raisedOrdinaryRestrictedYonedaFullyFaithful : raisedOrdinaryRestrictedYoneda.FullyFaithful :=
  ordinaryRestrictedYonedaFullyFaithful.comp
    ((AsSmall.equiv (C := Type 0)).congrRight (E := AsSmall.{1} FGᵒᵖ)).fullyFaithfulFunctor

/-- Lower a chain of lifted small types to the same chain of unlifted types. -/
def typesNerveIso : nerve (AsSmall.{1} (Type 0)) ≅ nerve (Type 0) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ x ⋙ AsSmall.down
      invFun := fun x ↦ x ⋙ AsSmall.up
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (fun _ ↦ rfl)

private def indexNerveIso : (SSet.uliftFunctor.{1, 0}).obj base.op ≅ nerve (AsSmall.{1} FGᵒᵖ) :=
  oppositeBaseIso ≪≫ nerveAsSmallIso.{0, 0, 1} FGᵒᵖ

private def indexRestrictionIso (Y : SSet.{1}) :
    (ihom (nerve (AsSmall.{1} FGᵒᵖ))).obj Y ≅
      (ihom ((SSet.uliftFunctor.{1, 0}).obj base.op)).obj Y where
  hom := (MonoidalClosed.pre indexNerveIso.hom).app Y
  inv := (MonoidalClosed.pre indexNerveIso.inv).app Y
  hom_inv_id := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, indexNerveIso.inv_hom_id,
      MonoidalClosed.pre_id, NatTrans.id_app]
  inv_hom_id := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, indexNerveIso.hom_inv_id,
      MonoidalClosed.pre_id, NatTrans.id_app]

/-- The ordinary nerve functor-category comparison, transported to the
actual opposite base and the nerve of small types. -/
def ordinaryRestrictedYonedaNerveIso :
    nerve (AsSmall.{1} FGᵒᵖ ⥤ AsSmall.{1} (Type 0)) ≅
      (ihom ((SSet.uliftFunctor.{1, 0}).obj base.op)).obj (nerve (Type 0)) :=
  nerveFunctorCategoryIso _ _ ≪≫ indexRestrictionIso _ ≪≫ (ihom _).mapIso typesNerveIso

/-- The actual discrete restricted Yoneda is the nerve of ordinary restricted
Yoneda, compared by evaluation and followed by discrete postcomposition. -/
theorem discreteRestrictedYoneda_factorization :
    discreteRestrictedYoneda = nerveMap raisedOrdinaryRestrictedYoneda ≫
      ordinaryRestrictedYonedaNerveIso.hom ≫ (ihom _).map discreteSpaces.{0} := by
  apply uncurry_injective
  rw [← Category.assoc, uncurry_natural_right]
  simp only [ordinaryRestrictedYonedaNerveIso, Iso.trans_hom, Functor.mapIso_hom,
    ← Category.assoc]
  rw [uncurry_natural_right, indexRestrictionIso, uncurry_pre_app, uncurry_natural_left,
    nerveFunctorCategoryIso_hom, uncurry_nerveFunctorCategoryComparison]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨a, y⟩
  obtain ⟨x, rfl⟩ := (isIso_iff_bijective (oppositeBaseIso.inv.app n)).1
    (by infer_instance) |>.2 a
  rw [uncurry_discreteRestrictedYoneda_app n x y]
  have ha : indexNerveIso.hom.app n (oppositeBaseIso.inv.app n x) =
      x.down ⋙ (AsSmall.up : FGᵒᵖ ⥤ AsSmall.{1} FGᵒᵖ) := by
    have hx : oppositeBaseIso.hom.app n (oppositeBaseIso.inv.app n x) = x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app oppositeBaseIso.inv_hom_id n) x
    simp only [indexNerveIso, Iso.trans_hom, NatTrans.comp_app, ConcreteCategory.comp_apply, hx]
    exact nerveAsSmallIso_hom_app n x
  let z : (nerve (AsSmall.{1} FGᵒᵖ) ⊗ nerve (AsSmall.{1} FGᵒᵖ ⥤ AsSmall.{1} (Type 0))).obj n :=
    ⟨indexNerveIso.hom.app n (oppositeBaseIso.inv.app n x),
      (nerveMap raisedOrdinaryRestrictedYoneda).app n y⟩
  let eval : (nerve (AsSmall.{1} FGᵒᵖ × (AsSmall.{1} FGᵒᵖ ⥤ AsSmall.{1} (Type 0)))).obj n → _ :=
    fun t ↦ discreteSpaces.{0}.app n (typesNerveIso.hom.app n
      ((nerveMap (ordinaryDiagramEvaluation _ _)).app n t))
  change _ = eval ((nerveProdComparison _ _).app n z)
  calc
    _ = eval (z.1.prod' z.2) := by
      have h := congrArg (fun t : (nerve (AsSmall.{1} FGᵒᵖ)).obj n ↦
        eval (t.prod' z.2)) ha
      exact h.symm
    _ = _ := congrArg eval (nerveProdComparison_app _ _ n z).symm

private theorem nerveMap_isFullyFaithful_of_fullyFaithful {C D : Type u}
    [SmallCategory C] [SmallCategory D] (F : C ⥤ D) (hF : F.FullyFaithful) :
    SimplicialMap.IsFullyFaithful (nerveMap F) := by
  apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).2
  intro x y
  obtain ⟨a, rfl⟩ := (nerveEquiv (C := C)).symm.surjective x
  obtain ⟨b, rfl⟩ := (nerveEquiv (C := C)).symm.surjective y
  have hconst : IsIso (ordinaryNerveHomConstantMap F a b) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    apply (isIso_iff_bijective _).2
    have h : (⇑((ordinaryNerveHomConstantMap F a b).app n)) =
        fun t : ULift (a ⟶ b) ↦ ULift.up (F.map t.down) := by
      funext t
      exact ordinaryNerveHomConstantMap_app F n t.down
    rw [h]
    exact ULift.up_bijective.comp (hF.homEquiv.bijective.comp ULift.down_bijective)
  have hmap : IsIso (ordinaryNerveRightMappingMap F a b) := by
    apply (isIso_comp_right_iff _ (ordinaryNerveRightMappingIso (F.obj a) (F.obj b)).hom).1
    rw [ordinaryNerveRightMappingIso_naturality]
    infer_instance
  unfold ordinaryNerveRightMappingMap rightMappingSpaceMapOfEq at hmap
  have : IsIso (rightMappingSpaceMap (nerveMap F) (nerveEquiv.symm a) (nerveEquiv.symm b)) :=
    (isIso_comp_right_iff _ (eqToHom _)).1 hmap
  exact hasSimplicialHomotopyInverse_of_isIso _

open LeanFormalizations.Quasicategories in
private theorem simplicialFullyFaithful_comp {X Y Z : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] [Z.Quasicategory] {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : SimplicialMap.IsFullyFaithful f) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful (f ≫ g) := by
  rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap]
    at hf hg ⊢
  intro x y
  let a := f.app (op ⦋0⦌) x
  let b := f.app (op ⦋0⦌) y
  let c := g.app (op ⦋0⦌) a
  let d := g.app (op ⦋0⦌) b
  let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex a b
  let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex c d
  let F := LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y
  let G := LeanFormalizations.Quasicategories.rightMappingSpaceMap g a b
  rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]
  exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan (F ≫ G)).1
    (categoricalEquivalences.comp_mem _ _
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan F).2 (hf x y))
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan G).2 (hg a b)))

/-- Restricted Yoneda into the printed presheaves of the finitely generated
abelian-group nerve is fully faithful as a map of simplicial sets. -/
theorem discreteRestrictedYoneda_isFullyFaithful :
    SimplicialMap.IsFullyFaithful discreteRestrictedYoneda := by
  rw [discreteRestrictedYoneda_factorization]
  let := quasicategory_ihom ((SSet.uliftFunctor.{1, 0}).obj base.op) (nerve (Type 0))
  let := quasicategory_ihom ((SSet.uliftFunctor.{1, 0}).obj base.op) spaces.{0}
  exact simplicialFullyFaithful_comp
    (nerveMap_isFullyFaithful_of_fullyFaithful _ raisedOrdinaryRestrictedYonedaFullyFaithful)
    (simplicialFullyFaithful_comp
      ((SimplicialMap.isGeometricEquivalence_iff _).1
        (SimplicialMap.IsCategoricalEquivalence.of_isIso ordinaryRestrictedYonedaNerveIso.hom)).1
      (discreteSpaces_postcomp_isFullyFaithful _))

end AbelianGroupInfinityIndComparison

end

end HigherToposTheory
