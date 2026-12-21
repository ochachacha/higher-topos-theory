module

public import HigherToposTheory.Chapter7.RelativeSingularPresheaf
public import HigherToposTheory.Chapter1.RealizedStandardProducts

import HigherToposTheory.Chapter1.RealizationHausdorff
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Relative mapping simplicial sets with arbitrary source map

The parameterized maps are genuine maps over the given base. The full mapping
simplicial set is the mounted relative singular set of the pullback, over the
whole source. For a finite simplicial parameter, the ordinary product with its
geometric realization gives the continuous family of relative maps.
-/

public section

open CategoryTheory Convexity Opposite TopologicalSpace
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeMappingSpace

noncomputable section

variable {Y : TopCat.{u}} (p q : Over Y)

/-- Continuous maps from the product of the source and a parameter space,
commuting pointwise with the original maps to the base. -/
abbrev Family (T : Type*) [TopologicalSpace T] :=
  { f : C(p.left × T, q.left) // ∀ z, q.hom (f z) = p.hom z.1 }

/-- The ordinary topological pullback projected to the source. -/
@[expose] def pullbackProjection : Over p.left :=
  Over.mk (TopCat.ofHom
    (⟨fun z : {z : p.left × q.left // q.hom z.2 = p.hom z.1} ↦ z.val.1,
      continuous_fst.comp continuous_subtype_val⟩ :
      C({z : p.left × q.left // q.hom z.2 = p.hom z.1}, p.left)))

/-- The full simplicial mapping space over the original base. -/
abbrev sections : SSet.{u} :=
  relativeSingularSet (pullbackProjection p q) ⊤

/-- The simplices of the full relative mapping space are the continuous
relative families on the actual topological simplices. -/
def simplexEquiv (n : SimplexCategory) :
    (sections p q).obj (op n) ≃ Family p q (StdSimplex ℝ (Fin (n.len + 1))) where
  toFun s :=
    ⟨⟨fun z ↦ (s.val (⟨z.1, trivial⟩, z.2)).val.2,
      (continuous_snd.comp continuous_subtype_val).comp
        (s.val.continuous.comp ((continuous_fst.subtype_mk _).prodMk continuous_snd))⟩,
      fun z ↦ (s.val (⟨z.1, trivial⟩, z.2)).property.trans
        (congrArg (fun x ↦ p.hom x) (s.property (⟨z.1, trivial⟩, z.2)))⟩
  invFun f :=
    ⟨⟨fun z ↦ ⟨(z.1.val, f.val (z.1.val, z.2)), f.property _⟩,
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (f.val.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          continuous_snd))).subtype_mk _⟩,
      fun _ ↦ rfl⟩
  left_inv s := by
    apply Subtype.ext
    ext z
    apply Subtype.ext
    exact Prod.ext (s.property z).symm rfl
  right_inv _ := rfl

/-- A simplicial operator acts by precomposition on the parameter. -/
theorem simplexEquiv_map {m n : SimplexCategory} (f : m ⟶ n)
    (s : (sections p q).obj (op n)) (z : p.left × StdSimplex ℝ (Fin (m.len + 1))) :
    (simplexEquiv p q m ((sections p q).map f.op s)).val z =
      (simplexEquiv p q n s).val (z.1, z.2.map f.toOrderHom) := by rfl

/-- The full relative mapping space is Kan for any source and target over the base. -/
theorem sections_kanComplex : SSet.KanComplex (sections p q) :=
  relativeSingularSet_kanComplex _ _

private def evaluate (x : p.left) : sections p q ⟶ TopCat.toSSet.obj q.left where
  app n := ↾fun s ↦ (q.left.toSSetObjEquiv n).symm
    ((simplexEquiv p q n.unop s).val.comp
      ((ContinuousMap.const _ x).prodMk (ContinuousMap.id _)))
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro s
    apply (q.left.toSSetObjEquiv n).injective
    change (q.left.toSSetObjEquiv n) ((q.left.toSSetObjEquiv n).symm _) =
      (q.left.toSSetObjEquiv n) ((TopCat.toSSet.obj q.left).map f
        ((q.left.toSSetObjEquiv m).symm _))
    rw [Equiv.apply_symm_apply]
    rfl

open SSet Topology in
private theorem continuousOnFiniteRealization {A T : Type*} [TopologicalSpace A]
    [TopologicalSpace T] (K : SSet.{u}) [K.Finite] (f : A × |K| → T)
    (h : ∀ s : K.N, Continuous
      (fun z : A × StdSimplex ℝ (Fin (s.dim + 1)) ↦ f (z.1, realizationPoint s.simplex z.2))) :
    Continuous f := by
  let D := Σ s : K.N, StdSimplex ℝ (Fin (s.dim + 1))
  let r (z : D) : |K| := realizationPoint z.1.simplex z.2
  have hc : Continuous r := continuous_sigma fun s ↦ continuous_realizationPoint s.simplex
  have hs : Function.Surjective r := by
    intro z
    obtain ⟨s, t, h⟩ := exists_nonDegenerate_realizationPoint z
    exact ⟨⟨s, t⟩, h⟩
  let : T2Space |K| := t2Space_realization K
  have hp : IsProperMap (Prod.map (id : A → A) r) := isProperMap_id.prodMap hc.isProperMap
  apply (hp.isClosedMap.isQuotientMap hp.continuous
    (Function.surjective_id.prodMap hs)).continuous_iff.mpr
  let e : (Σ s : K.N, StdSimplex ℝ (Fin (s.dim + 1)) × A) ≃ₜ A × D :=
    (Homeomorph.sigmaProdDistrib : D × A ≃ₜ _).symm.trans (Homeomorph.prodComm _ _)
  refine e.isQuotientMap.continuous_iff.mpr ?_
  exact continuous_sigma fun s ↦ (h s).comp continuous_swap

open SSet in
private def restrictFamily (K : SSet.{u}) (f : Family p q |K|)
    (n : SimplexCategory) (a : K.obj (op n)) :
    Family p q (StdSimplex ℝ (Fin (n.len + 1))) :=
  ⟨f.val.comp ((ContinuousMap.id _).prodMap ⟨_, continuous_realizationPoint (d := n.len) a⟩),
    fun z ↦ f.property (z.1, realizationPoint (d := n.len) a z.2)⟩

open SSet in
private def fromFamily (K : SSet.{u}) (f : Family p q |K|) : K ⟶ sections p q where
  app n := ↾fun a ↦ (simplexEquiv p q n.unop).symm (restrictFamily p q K f n.unop a)
  naturality m n k := by
    apply ConcreteCategory.hom_ext
    intro a
    apply (simplexEquiv p q n.unop).injective
    apply Subtype.ext
    ext z
    change ((simplexEquiv p q n.unop) ((simplexEquiv p q n.unop).symm _)).val z =
      (simplexEquiv p q n.unop ((sections p q).map k.unop.op
        ((simplexEquiv p q m.unop).symm _))).val z
    rw [simplexEquiv_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change f.val (z.1, realizationPoint (K.map k a) z.2) =
      f.val (z.1, realizationPoint a (z.2.map k.unop.toOrderHom))
    rw [← realizationPoint_map]
    rfl

open SSet in
private def pointwise (K : SSet.{u}) (g : K ⟶ sections p q) (x : p.left) : |K| ⟶ q.left :=
  (sSetTopAdj.homEquiv K q.left).symm (g ≫ evaluate p q x)

open SSet in
private theorem pointwise_apply (K : SSet.{u}) (g : K ⟶ sections p q) (x : p.left)
    {d : ℕ} (a : K _⦋d⦌) (t : StdSimplex ℝ (Fin (d + 1))) :
    pointwise p q K g x (realizationPoint a t) =
      (simplexEquiv p q ⦋d⦌ (g.app _ a)).val (x, t) := by
  rw [realizationPoint_homEquiv_apply]
  dsimp only [pointwise]
  rw [Equiv.apply_symm_apply]
  change ((q.left.toSSetObjEquiv (op ⦋d⦌)) ((q.left.toSSetObjEquiv (op ⦋d⦌)).symm _)) t = _
  rw [Equiv.apply_symm_apply]
  rfl

open SSet in
private def toFamily (K : SSet.{u}) [K.Finite] (g : K ⟶ sections p q) :
    Family p q |K| :=
  ⟨⟨fun z ↦ pointwise p q K g z.1 z.2,
    continuousOnFiniteRealization K _ (fun s ↦
      (simplexEquiv p q ⦋s.dim⦌ (g.app _ s.simplex)).val.continuous.congr
        (fun z ↦ (pointwise_apply p q K g z.1 s.simplex z.2).symm))⟩,
    fun z ↦ by
      obtain ⟨n, a, t, ht⟩ := exists_realizationPoint z.2
      change q.hom (pointwise p q K g z.1 z.2) = _
      rw [← ht, pointwise_apply]
      exact (simplexEquiv p q ⦋n⦌ (g.app _ a)).property _⟩

open SSet in
/-- The finite-parameter adjunction for the full relative mapping simplicial set. -/
def finiteFamilyEquiv (K : SSet.{u}) [K.Finite] : (K ⟶ sections p q) ≃ Family p q |K| where
  toFun := toFamily p q K
  invFun := fromFamily p q K
  left_inv g := by
    ext n a
    apply (simplexEquiv p q n.unop).injective
    apply Subtype.ext
    ext z
    change ((simplexEquiv p q n.unop) ((simplexEquiv p q n.unop).symm _)).val z = _
    rw [Equiv.apply_symm_apply]
    exact pointwise_apply p q K g z.1 a z.2
  right_inv f := by
    apply Subtype.ext
    ext z
    obtain ⟨n, a, t, ht⟩ := exists_realizationPoint z.2
    change pointwise p q K (fromFamily p q K f) z.1 z.2 = f.val z
    rw [← ht, pointwise_apply]
    change ((simplexEquiv p q ⦋n⦌) ((simplexEquiv p q ⦋n⦌).symm _)).val (z.1, t) = _
    rw [Equiv.apply_symm_apply]
    exact congrArg (fun w ↦ f.val (z.1, w)) ht

open SSet in
/-- Evaluation of the adjunction on a simplex in the finite parameter. -/
theorem finiteFamilyEquiv_apply (K : SSet.{u}) [K.Finite] (g : K ⟶ sections p q)
    (x : p.left) {d : ℕ} (a : K _⦋d⦌) (t : StdSimplex ℝ (Fin (d + 1))) :
    (finiteFamilyEquiv p q K g).val (x, realizationPoint a t) =
      (simplexEquiv p q ⦋d⦌ (g.app _ a)).val (x, t) :=
  pointwise_apply p q K g x a t

open SSet in
/-- Naturality of the adjunction under precomposition in the finite parameter. -/
theorem finiteFamilyEquiv_naturality {K L : SSet.{u}} [K.Finite] [L.Finite]
    (f : K ⟶ L) (g : L ⟶ sections p q) (z : p.left × |K|) :
    (finiteFamilyEquiv p q K (f ≫ g)).val z =
      (finiteFamilyEquiv p q L g).val (z.1, toTop.map f z.2) := by
  obtain ⟨n, a, t, ht⟩ := exists_realizationPoint z.2
  change (finiteFamilyEquiv p q K (f ≫ g)).val (z.1, z.2) = _
  rw [← ht, realizationPoint_naturality, finiteFamilyEquiv_apply, finiteFamilyEquiv_apply]
  rfl

end
end HigherToposTheory.RelativeMappingSpace
