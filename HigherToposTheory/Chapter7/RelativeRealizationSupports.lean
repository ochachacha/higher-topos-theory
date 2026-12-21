module

public import HigherToposTheory.Chapter7.RealizedCoveringNerve

import Mathlib.Data.Finset.Sort

/-!
# Barycentric coordinates of an antitone family of basic opens

This is the relative realization used in
[HTT Lemma 7.1.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=722).
A finite set of labels has its own open of definition. Its open may be
strictly smaller than the intersection of the opens attached to individual labels.
-/

public section

open CategoryTheory Convexity Opposite TopologicalSpace
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeRealization

/-- The open Fσ subsets of the base of a relative realization. -/
abbrev BasicOpens (Y : TopCat.{u}) : Set (Opens Y) :=
  {U | (U : Set Y) ∈ paracompactOpenBasis Y}

/-- The opens assigned to finite sets of labels in HTT 7.1.5.2. -/
structure SupportOpens (Y : TopCat.{u}) (V : Type u) where
  opens : Finset V → Opens Y
  basic : ∀ s, opens s ∈ BasicOpens Y
  antitone : Antitone opens
  empty : opens ∅ = ⊤

namespace SupportOpens

noncomputable section

variable {Y : TopCat.{u}} {V : Type u} [LinearOrder V]

/-- The set of vertices of an ordered simplex, including degenerate simplices. -/
@[expose] def labels {n : SimplexCategory} (a : (orderedSimplex V).obj (op n)) : Finset V :=
  Finset.univ.image (orderedSimplexEquiv n a)

theorem labels_map_subset {m n : SimplexCategory} (f : m ⟶ n)
    (a : (orderedSimplex V).obj (op n)) :
    labels ((orderedSimplex V).map f.op a) ⊆ labels a := by
  intro v hv
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
  rw [orderedSimplexEquiv_map]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ (f.toOrderHom i))

theorem labels_nonempty {n : SimplexCategory} (a : (orderedSimplex V).obj (op n)) :
    (labels a).Nonempty :=
  ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (0 : Fin (n.len + 1)))⟩

variable (U : SupportOpens Y V)

/-- At a basic open, take the literal subcomplex of the ordered simplex with
vertices supported by that open. -/
@[expose] def subcomplex (O : BasicOpens Y) : (orderedSimplex V).Subcomplex where
  obj _ := {a | O.1 ≤ U.opens (labels a)}
  map f a ha := ha.trans (U.antitone (labels_map_subset f.unop a))

/-- The supported simplicial presheaf on the open Fσ basis. -/
@[expose] def presheaf : (BasicOpens Y)ᵒᵖ ⥤ SSet.{u} where
  obj O := (U.subcomplex O.unop).toSSet
  map {O W} f := Subfunctor.homOfLe (by
    intro _ a ha
    change O.unop.val ≤ U.opens (labels a) at ha
    change W.unop.val ≤ U.opens (labels a)
    exact (show W.unop.val ≤ O.unop.val from leOfHom f.unop).trans ha)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Simplex operators in the presheaf are the operators of the ordered
simplex on the underlying monotone maps. -/
theorem presheaf_obj_map_val (O : BasicOpens Y) {m n : SimplexCategory} (f : m ⟶ n)
    (a : (U.presheaf.obj (op O)).obj (op n)) :
    ((U.presheaf.obj (op O)).map f.op a).val = (orderedSimplex V).map f.op a.val := by
  rfl

/-- The original relative realization, still over the given base. -/
abbrev realization : Over Y := RelativeRealization.obj U.presheaf

private def cellWeights (z : Cells U.presheaf) : StdSimplex ℝ V :=
  z.2.2.map (orderedSimplexEquiv z.1.2.1 z.1.2.2.val)

/-- The weights on the actual relative realization quotient. -/
def weights : Space U.presheaf → StdSimplex ℝ V :=
  Quot.lift (U.cellWeights)
    (by
      rintro _ _ (⟨f, n, a, x, t⟩ | ⟨O, f, a, x, t⟩)
      · rw [cell_eq, cell_eq]
        rfl
      · rw [cell_eq, cell_eq]
        change t.map (orderedSimplexEquiv _ ((orderedSimplex V).map f.op a.val)) =
          (t.map f.toOrderHom).map (orderedSimplexEquiv _ a.val)
        rw [orderedSimplexEquiv_map, StdSimplex.map_map]
        rfl)

/-- Weights on a generating cell are the pushforward of the simplex coordinates. -/
@[simp] theorem weights_ι (O : BasicOpens Y) (n : SimplexCategory)
    (a : (U.presheaf.obj (op O)).obj (op n))
    (z : O.1 × StdSimplex ℝ (Fin (n.len + 1))) :
    U.weights (ι U.presheaf O n a z) = z.2.map (orderedSimplexEquiv n a.val) := by
  rw [ι_apply_eq_mk, cell_eq]
  rfl

/-- Each barycentric coordinate on the relative realization is continuous. -/
theorem continuous_coordinate (v : V) :
    Continuous (fun z ↦ (U.weights z).weights v) := by
  apply isQuotientMap_quot_mk.continuous_iff.mpr
  apply continuous_sigma
  intro a
  exact (StdSimplex.continuous_weights_apply ℝ v).comp
    ((StdSimplex.continuous_map ℝ (orderedSimplexEquiv a.2.1 a.2.2.val)).comp continuous_snd)

/-- A point lies over the original open for its entire finite barycentric support. -/
theorem base_mem_opens_support (z : Space U.presheaf) :
    base U.presheaf z ∈ U.opens (U.weights z).weights.support := by
  induction z using Quot.ind with
  | _ z =>
    obtain ⟨⟨O, n, a⟩, x, t⟩ := z
    rw [base_mk]
    change (x : Y) ∈ U.opens (t.map (orderedSimplexEquiv n a.val)).weights.support
    have hs : (t.map (orderedSimplexEquiv n a.val)).weights.support ⊆ labels a.val := by
      intro v hv
      by_contra hn
      apply (Finsupp.mem_support_iff.mp hv)
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨i, rfl⟩
      exact hn (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact U.antitone hs (a.property x.property)

private def enumeration {s : Finset V} (hs : s.Nonempty) :
    Fin (s.card - 1 + 1) ≃o s :=
  s.orderIsoOfFin (Nat.sub_add_cancel (Finset.card_pos.mpr hs)).symm

private def chartLabels {s : Finset V} (hs : s.Nonempty) :
    (orderedSimplex V).obj (op ⦋s.card - 1⦌) :=
  (orderedSimplexEquiv _).symm
    ⟨fun i ↦ (enumeration hs i).val, fun _ _ h ↦ (enumeration hs).monotone h⟩

@[simp] private theorem chartLabels_apply {s : Finset V} (hs : s.Nonempty)
    (i : Fin (s.card - 1 + 1)) :
    orderedSimplexEquiv _ (chartLabels hs) i = (enumeration hs i).val := by
  unfold chartLabels
  rw [Equiv.apply_symm_apply]
  rfl

private theorem labels_chartLabels {s : Finset V} (hs : s.Nonempty) :
    labels (chartLabels hs) = s := by
  ext v
  constructor
  · intro hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    rw [chartLabels_apply]
    exact (enumeration hs i).property
  · intro hv
    refine Finset.mem_image.2 ⟨(enumeration hs).symm ⟨v, hv⟩, Finset.mem_univ _, ?_⟩
    rw [chartLabels_apply, OrderIso.apply_symm_apply]

private def chartSimplex {s : Finset V} (hs : s.Nonempty) :
    ((U.presheaf.obj (op ⟨U.opens s, U.basic s⟩)).obj (op ⦋s.card - 1⦌)) :=
  ⟨chartLabels hs, by change U.opens s ≤ U.opens (labels (chartLabels hs)); rw [labels_chartLabels]⟩

/-- The simplex chart on the original open assigned to a nonempty finite label set. -/
def chart (s : Finset V) (hs : s.Nonempty) :
    C(U.opens s × StdSimplex ℝ s, Space U.presheaf) :=
  (ι U.presheaf ⟨U.opens s, U.basic s⟩ _ (U.chartSimplex hs)).comp
    ((ContinuousMap.id _).prodMap ⟨_, StdSimplex.continuous_map ℝ (enumeration hs).symm⟩)

@[simp] theorem base_chart (s : Finset V) (hs : s.Nonempty)
    (x : U.opens s) (t : StdSimplex ℝ s) :
    base U.presheaf (U.chart s hs (x, t)) = (x : Y) :=
  base_ι _ _ _ _ _

@[simp] theorem weights_chart (s : Finset V) (hs : s.Nonempty)
    (x : U.opens s) (t : StdSimplex ℝ s) :
    U.weights (U.chart s hs (x, t)) = t.map Subtype.val := by
  change U.weights (ι U.presheaf _ _ (U.chartSimplex hs) (x, t.map (enumeration hs).symm)) = _
  rw [weights_ι, StdSimplex.map_map]
  congr 1
  funext i
  change orderedSimplexEquiv _ (chartLabels hs) ((enumeration hs).symm i) = i.val
  rw [chartLabels_apply, OrderIso.apply_symm_apply]

/-- Any barycentric vector over the open assigned to its support is realized
by a point of the original quotient. -/
theorem exists_base_weights (x : Y) (w : StdSimplex ℝ V)
    (hx : x ∈ U.opens w.weights.support) :
    ∃ z : Space U.presheaf, base U.presheaf z = x ∧ U.weights z = w := by
  let s := w.weights.support
  have hs : s.Nonempty := w.support_weights_nonempty
  obtain ⟨t, ht⟩ := (StdSimplex.mem_range_map_iff (Subtype.val : s → V) w).2 (by
    intro v hv
    exact Finsupp.notMem_support_iff.1 (fun h ↦ hv ⟨⟨v, h⟩, rfl⟩))
  refine ⟨U.chart s hs (⟨x, hx⟩, t), base_chart U s hs _ _, ?_⟩
  exact (weights_chart U s hs _ _).trans ht

end

end SupportOpens
end HigherToposTheory.RelativeRealization
