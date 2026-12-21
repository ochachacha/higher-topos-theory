module

public import HigherToposTheory.Chapter7.RelativeMappingSpace
public import HigherToposTheory.Chapter7.RelativeRealizationSupports

/-!
# Relative sections with locally finite support neighborhoods

This is the literal simplicial subset defined by condition (∗) of
[HTT Lemma 7.1.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=722).
There is a test against the original open for every finite set of labels.
-/

public section

open CategoryTheory Convexity Opposite Set TopologicalSpace
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeRealization.SupportOpens

noncomputable section

variable {Y : TopCat.{u}} {V : Type u} (U : SupportOpens Y V)

variable {A D : Type*} [TopologicalSpace A] [TopologicalSpace D]

/-- Closed coordinate supports admit a locally finite family of open
neighborhoods satisfying all the original finite intersection tests. -/
@[expose] def HasSupportNeighborhoods (b : A → Y) (φ : V → A → ℝ) : Prop :=
  ∃ O : V → Opens A, LocallyFinite (fun v ↦ (O v : Set A)) ∧
    (∀ v, tsupport (φ v) ⊆ O v) ∧
    ∀ s : Finset V, (⋂ v ∈ s, (O v : Set A)) ⊆ b ⁻¹' (U.opens s : Set Y)

variable {U} in
theorem HasSupportNeighborhoods.precomp {b : A → Y} {φ : V → A → ℝ}
    (h : U.HasSupportNeighborhoods b φ) {f : D → A} (hf : Continuous f) :
    U.HasSupportNeighborhoods (b ∘ f) (fun v ↦ φ v ∘ f) := by
  obtain ⟨O, hlf, hs, ht⟩ := h
  refine ⟨fun v ↦ ⟨f ⁻¹' (O v : Set A), (O v).isOpen.preimage hf⟩,
    hlf.preimage_continuous hf, fun v ↦ (tsupport_comp_subset_preimage (φ v) hf).trans
      (preimage_mono (hs v)), fun s x hx ↦ ht s ?_⟩
  exact mem_iInter₂.2 fun v hv ↦ mem_iInter₂.1 hx v hv

variable {U} in
/-- The closed supports themselves must pass every finite intersection test. -/
theorem HasSupportNeighborhoods.closed_support_intersection {b : A → Y} {φ : V → A → ℝ}
    (h : U.HasSupportNeighborhoods b φ) (s : Finset V) :
    (⋂ v ∈ s, tsupport (φ v)) ⊆ b ⁻¹' (U.opens s : Set Y) := by
  obtain ⟨O, _, hs, ht⟩ := h
  exact (iInter₂_mono fun v _ ↦ hs v).trans (ht s)

variable [LinearOrder V] (p : Over Y)

/-- The coordinate on an actual continuous family of relative sections. -/
def coordinate {T : Type*} [TopologicalSpace T]
    (g : RelativeMappingSpace.Family p U.realization T) (v : V) : C(p.left × T, ℝ) :=
  ⟨fun z ↦ (U.weights (g.val z)).weights v, (U.continuous_coordinate v).comp g.val.continuous⟩

@[simp] theorem coordinate_apply {T : Type*} [TopologicalSpace T]
    (g : RelativeMappingSpace.Family p U.realization T) (v : V) (z : p.left × T) :
    U.coordinate p g v z = (U.weights (g.val z)).weights v := by
  rfl

/-- The original relative mapping simplicial set into the relative realization. -/
abbrev sections : SSet.{u} := RelativeMappingSpace.sections p U.realization

/-- Literal condition (∗) on the full relative mapping simplicial set. -/
@[expose] def locallyFiniteSections : (U.sections p).Subcomplex where
  obj n := {g | U.HasSupportNeighborhoods (fun z ↦ p.hom z.1)
    (fun v ↦ U.coordinate p (RelativeMappingSpace.simplexEquiv p U.realization n.unop g) v)}
  map {m n} f g hg := by
    let k : p.left × StdSimplex ℝ (Fin (n.unop.len + 1)) →
        p.left × StdSimplex ℝ (Fin (m.unop.len + 1)) := fun z ↦ (z.1, z.2.map f.unop.toOrderHom)
    have hk : Continuous k := continuous_fst.prodMk
      ((StdSimplex.continuous_map ℝ f.unop.toOrderHom).comp continuous_snd)
    let φ (v : V) := U.coordinate p
      (RelativeMappingSpace.simplexEquiv p U.realization m.unop g) v
    let ψ (v : V) := U.coordinate p
      (RelativeMappingSpace.simplexEquiv p U.realization n.unop ((U.sections p).map f g)) v
    have he : (fun v ↦ ⇑(ψ v)) = fun v ↦ ⇑(φ v) ∘ k := by
      funext v z
      exact congrArg (fun w ↦ (U.weights w).weights v)
        (RelativeMappingSpace.simplexEquiv_map p U.realization f.unop g z)
    change U.HasSupportNeighborhoods (fun z ↦ p.hom z.1) (fun v ↦ ⇑(ψ v))
    rw [he]
    exact hg.precomp hk

open SSet in
/-- A continuous family passes condition (∗) on every realized simplex of
its parameter. Each simplex can have its own family of open neighborhoods. -/
@[expose] def HasSimplexSupportNeighborhoods {K : SSet.{u}}
    (g : RelativeMappingSpace.Family p U.realization |K|) : Prop :=
  ∀ (n : SimplexCategoryᵒᵖ) (a : K.obj n),
    U.HasSupportNeighborhoods
      (fun z : p.left × StdSimplex ℝ (Fin (n.unop.len + 1)) ↦ p.hom z.1)
      (fun v z ↦ U.coordinate p g v (z.1, realizationPoint (d := n.unop.len) a z.2))

open SSet in
theorem finiteFamily_range_le_iff {K : SSet.{u}} [K.Finite] (g : K ⟶ U.sections p) :
    Subcomplex.range g ≤ U.locallyFiniteSections p ↔ U.HasSimplexSupportNeighborhoods p
      (RelativeMappingSpace.finiteFamilyEquiv p U.realization K g) := by
  have h (n : SimplexCategoryᵒᵖ) (a : K.obj n) :
      (g.app n a) ∈ (U.locallyFiniteSections p).obj n ↔
        U.HasSupportNeighborhoods
          (fun z : p.left × StdSimplex ℝ (Fin (n.unop.len + 1)) ↦ p.hom z.1)
          (fun v z ↦ U.coordinate p (RelativeMappingSpace.finiteFamilyEquiv p U.realization K g) v
            (z.1, realizationPoint (d := n.unop.len) a z.2)) := by
    change U.HasSupportNeighborhoods (fun z ↦ p.hom z.1)
      (fun v ↦ U.coordinate p (RelativeMappingSpace.simplexEquiv p U.realization n.unop
        (g.app n a)) v) ↔ _
    simp only [coordinate_apply, RelativeMappingSpace.finiteFamilyEquiv_apply]
    rfl
  constructor
  · intro hg n a
    exact (h n a).1 (hg n ⟨a, rfl⟩)
  · intro hg n z hz
    obtain ⟨a, rfl⟩ := hz
    exact (h n a).2 (hg n a)

open SSet in
/-- The finite-parameter adjunction for the literal simplicial subset. The
topological condition is tested on each simplex of the parameter. -/
def finiteLocallyFiniteFamilyEquiv (K : SSet.{u}) [K.Finite] :
    (K ⟶ (U.locallyFiniteSections p).toSSet) ≃
      {g : RelativeMappingSpace.Family p U.realization |K| // U.HasSimplexSupportNeighborhoods p g} where
  toFun f :=
    let g := f ≫ (U.locallyFiniteSections p).ι
    ⟨RelativeMappingSpace.finiteFamilyEquiv p U.realization K g,
      (U.finiteFamily_range_le_iff p g).1 (by
        intro n z hz
        obtain ⟨a, rfl⟩ := hz
        exact (f.app n a).property)⟩
  invFun g :=
    let e := RelativeMappingSpace.finiteFamilyEquiv p U.realization K
    Subcomplex.lift (e.symm g.val)
      ((U.finiteFamily_range_le_iff p _).2 ((e.apply_symm_apply g.val).symm ▸ g.property))
  left_inv f := by
    rw [← cancel_mono (U.locallyFiniteSections p).ι]
    simp
  right_inv g := by
    apply Subtype.ext
    simp

open SSet in
/-- A global witness on a finite parameter restricts to the simplexwise
witnesses needed for a map into the literal subset. -/
theorem finiteFamily_range_le_locallyFiniteSections {K : SSet.{u}} [K.Finite]
    (g : K ⟶ U.sections p)
    (h : U.HasSupportNeighborhoods (fun z ↦ p.hom z.1)
      (fun v ↦ U.coordinate p (RelativeMappingSpace.finiteFamilyEquiv p U.realization K g) v)) :
    Subcomplex.range g ≤ U.locallyFiniteSections p := by
  apply (U.finiteFamily_range_le_iff p g).2
  intro n a
  exact h.precomp (continuous_fst.prodMk ((continuous_realizationPoint a).comp continuous_snd))

end
end HigherToposTheory.RelativeRealization.SupportOpens
