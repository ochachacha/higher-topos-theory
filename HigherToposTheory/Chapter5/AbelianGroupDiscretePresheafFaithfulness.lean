module

public import HigherToposTheory.Chapter1.DiscreteSpaces
public import HigherToposTheory.Chapter4.FullSubcategoryFactorization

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

end

end HigherToposTheory
