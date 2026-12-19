module

public import HigherToposTheory.Chapter2.TruncatedKanComplexes
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import HigherToposTheory.Chapter2.TruncatedKanSimplexExtensions
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.KanPushoutGluing
import LeanFormalizations.Quasicategories.KanQuillenCriterion
import LeanFormalizations.Quasicategories.PrefixPointJoinHorn
import LeanFormalizations.Quasicategories.PrefixPointJoinHornPushout
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.LiftingProperties.Limits
import Mathlib.CategoryTheory.LiftingProperties.PushoutProduct
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting

/-!
# Truncation and the diagonal into a boundary cotensor

[HTT Lemma 5.5.6.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=514)
(April 2017 edition, printed p. 496): a Kan complex `X` is `k`-truncated for
`k ≥ -2` exactly when the diagonal `X ⟶ X^{∂Δ[k+2]}` is a homotopy
equivalence.

The printed proof evaluates at a vertex and computes the homotopy groups of the
fibers. Here the diagonal factors through the cotensor with `Δ[k+2]`, whose
constant map is already an equivalence. The diagonal is therefore an
equivalence exactly when restriction `X^{Δ[n]} ⟶ X^{∂Δ[n]}` is a trivial Kan
fibration, with `n = k + 2`. By adjunction this asks for extensions along the
boundary of `Δ[n] ⊗ Δ[d]` for every `d`. Every cell missing from that boundary
has dimension at least `n`, so the strict simplex-extension criterion for
truncation gives one implication. For the other, write `∂Δ[m+1]` as a horn with
one face attached along `∂Δ[m]`. Since horn restriction is trivial, triviality
passes from `m` to `m + 1`. The case `k = -2` needs no separate treatment.
Evaluation at a vertex is a retraction of the diagonal, which recovers the
printed conclusion that `X` is `k`-truncated exactly when evaluation is a
trivial Kan fibration.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty
open CartesianMonoidalCategory (snd lift)
open LeanFormalizations.Quasicategories SSet
open scoped Simplicial MonoidalCategory.Arrow SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-- The diagonal `X ⟶ X^K` sends each simplex of `X` to the constant family over `K`. -/
def cotensorDiagonal (K X : SSet.{u}) : X ⟶ (ihom K).obj X :=
  curry (snd K X)

/-- Restricting a constant family along `f : A ⟶ K` gives the constant family over `A`. -/
@[reassoc]
theorem cotensorDiagonal_pre {A K : SSet.{u}} (f : A ⟶ K) (X : SSet.{u}) :
    cotensorDiagonal K X ≫ (pre f).app X = cotensorDiagonal A X := by
  rw [cotensorDiagonal, curry_pre_app, CartesianMonoidalCategory.whiskerRight_snd]
  rfl

private theorem cotensorDiagonal_point_hom (X : SSet.{u}) :
    cotensorDiagonal (Δ[0] : SSet.{u}) X ≫ pointCotensorNatIso.hom.app X = 𝟙 X := by
  rw [pointCotensorNatIso_hom_app, cotensorDiagonal, CartesianMonoidalCategory.comp_lift_assoc,
    SSet.comp_const, Category.comp_id]
  have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (curry (snd (Δ[0] : SSet.{u}) X)) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 X) ≫
        ((Δ[0] : SSet.{u}) ◁ curry (snd (Δ[0] : SSet.{u}) X)) := by
    simp
  rw [h, Category.assoc, ← uncurry_eq, uncurry_curry]
  exact CartesianMonoidalCategory.lift_snd _ _

private theorem isIso_kan_of_rlp {E B : SSet.{u}} {p : E ⟶ B}
    (h : (monomorphisms SSet.{u}).rlp p) : IsIso (toKanHomotopyCategory.map p) :=
  isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
    (categoricalEquivalence_of_rlp_monomorphisms h)

/-- The diagonal into `X^{∂Δ[n]}` is a Kan equivalence exactly when restriction
from `X^{Δ[n]}` is one. -/
private theorem isIso_kan_cotensorDiagonal_boundary_iff (X : SSet.{u}) [X.KanComplex] (n : ℕ) :
    IsIso (toKanHomotopyCategory.map (cotensorDiagonal (∂Δ[n] : SSet.{u}) X)) ↔
      IsIso (toKanHomotopyCategory.map ((pre (boundary n).ι).app X)) := by
  let F := toKanHomotopyCategory.{u}
  let t := stdSimplex.isTerminalObj₀.{u}.from (Δ[n] : SSet.{u})
  have h₀ : cotensorDiagonal (Δ[0] : SSet.{u}) X = pointCotensorNatIso.inv.app X := by
    rw [← cancel_mono (pointCotensorNatIso.hom.app X), cotensorDiagonal_point_hom,
      Iso.inv_hom_id_app]
    rfl
  have : IsIso (cotensorDiagonal (Δ[0] : SSet.{u}) X) := by
    rw [h₀]
    infer_instance
  have ht : IsIso (F.map t) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map t).1
      (simplicialGeometricWeakEquivalences_stdSimplex t)
  have hpre : IsIso (F.map ((pre t).app X)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      ((isIso_toKanHomotopyCategory_map_iff_pre t).1 ht X)
  have hδ : cotensorDiagonal (∂Δ[n] : SSet.{u}) X =
      (cotensorDiagonal (Δ[0] : SSet.{u}) X ≫ (pre t).app X) ≫ (pre (boundary n).ι).app X := by
    rw [cotensorDiagonal_pre, cotensorDiagonal_pre]
  rw [hδ, F.map_comp, F.map_comp, isIso_comp_left_iff]

/-- Lifting against `g` after restricting along `f` is symmetric in `f` and `g`:
both say that `X` extends along the pushout-product of `f` and `g`. -/
private theorem hasLiftingProperty_pre_comm {A B K L : SSet.{u}} (f : A ⟶ B) (g : K ⟶ L)
    (X : SSet.{u}) :
    HasLiftingProperty g ((pre f).app X) ↔ HasLiftingProperty f ((pre g).app X) := by
  rw [← Arrow.PushoutProduct.hasLiftingProperty_mk_isTerminal_iff (X := X)
      stdSimplex.isTerminalObj₀.{u},
    ← Arrow.PushoutProduct.hasLiftingProperty_mk_isTerminal_iff (X := X)
      stdSimplex.isTerminalObj₀.{u}]
  exact HasLiftingProperty.iff_of_arrow_iso_left (Arrow.PushoutProduct.braiding _ _) _

/-- A monomorphism whose missing simplices all have dimension at least `n`
lifts against every map that lifts against the boundaries of dimension at least `n`. -/
private theorem hasLiftingProperty_of_dim_le {A B X Y : SSet.{u}} (j : A ⟶ B) [Mono j]
    (p : X ⟶ Y) (n : ℕ) (hj : ∀ d : ℕ, d < n → ∀ x : B _⦋d⦌, x ∈ Set.range (j.app _))
    (hp : ∀ m : ℕ, n ≤ m → HasLiftingProperty (boundary m).ι p) : HasLiftingProperty j p := by
  let W := MorphismProperty.ofHoms (fun m : {m : ℕ // n ≤ m} ↦ (boundary.{u} m.1).ι)
  have hW : W.rlp p := by
    rintro _ _ _ ⟨m⟩
    exact hp m.1 m.2
  refine transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp.{u} W ℕ j
    ⟨(relativeCellComplexOfMono j).transfiniteCompositionOfShape' (fun s ↦ ?_)⟩ p hW
  have hs : n ≤ s.j := by
    by_contra h
    exact s.k.notMem (hj s.j (by omega) s.k.simplex)
  exact MorphismProperty.ofHoms.mk (⟨s.j, hs⟩ : {m : ℕ // n ≤ m})

private theorem hasLiftingProperty_boundary_iff {X : SSet.{u}} (m : ℕ) :
    HasLiftingProperty (boundary m).ι (stdSimplex.isTerminalObj₀.from X) ↔
      ∀ a : (∂Δ[m] : SSet.{u}) ⟶ X, ∃ b : (Δ[m] : SSet.{u}) ⟶ X, (boundary m).ι ≫ b = a := by
  refine ⟨fun h a ↦ ?_, fun h ↦ ⟨fun {a _} _ ↦ ?_⟩⟩
  · obtain ⟨l⟩ := (h.sq_hasLift (CommSq.mk (stdSimplex.isTerminalObj₀.hom_ext
      (a ≫ stdSimplex.isTerminalObj₀.from X)
      ((boundary m).ι ≫ stdSimplex.isTerminalObj₀.from _)))).exists_lift
    exact ⟨l.l, l.fac_left⟩
  · obtain ⟨b, hb⟩ := h a
    exact CommSq.HasLift.mk' ⟨b, hb, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- Triviality of boundary restriction passes from `∂Δ[m]` to `∂Δ[m + 1]`: the new
boundary is a horn with one face attached along `∂Δ[m]`. -/
private theorem rlp_pre_boundary_succ {X : SSet.{u}} [X.KanComplex] (m : ℕ)
    (h : (monomorphisms SSet.{u}).rlp ((pre (boundary m).ι).app X)) :
    (monomorphisms SSet.{u}).rlp ((pre (boundary (m + 1)).ι).app X) := by
  let j₁ := prefixPointJoinBoundaryToBoundary.{u} m
  let j₂ := (boundary.{u} (m + 1)).ι
  have hanod : anodyneExtensions (j₁ ≫ j₂) := by
    have hj : j₁ ≫ j₂ = (prefixPointJoinBoundaryIso m).hom ≫ (horn (m + 1) 0).ι := by
      rw [prefixPointJoinBoundaryIso_hom_ι]
      exact prefixPointJoinBoundaryToBoundary_ι m
    rw [hj]
    exact anodyneExtensions.comp_mem _ _ (anodyneExtensions.of_isIso _)
      (anodyneExtensions.horn_ι 0)
  have h₁ : (monomorphisms SSet.{u}).rlp ((pre j₁).app X) := by
    intro K L g hg
    rw [hasLiftingProperty_pre_comm]
    have : HasLiftingProperty (boundary m).ι ((pre g).app X) :=
      (hasLiftingProperty_pre_comm _ _ X).1 (h g hg)
    exact (prefixPointJoinBoundary_isPushout m).hasLiftingProperty _
  have hcomp : (pre (j₁ ≫ j₂)).app X = (pre j₂).app X ≫ (pre j₁).app X := by
    rw [pre_map, NatTrans.comp_app]
  have hiso := isIso_kan_of_rlp (anodyneExtensions.rlp_pre (Q := X) hanod)
  have := isIso_kan_of_rlp h₁
  rw [hcomp, Functor.map_comp, isIso_comp_right_iff] at hiso
  exact (rlp_monomorphisms_iff_isIso_toKanHomotopyCategory_map_of_fibration _).2 hiso

/-- Restriction `X^{Δ[n]} ⟶ X^{∂Δ[n]}` is a trivial Kan fibration exactly when the
Kan complex `X` is `(n - 2)`-truncated. -/
theorem isHomotopyTruncated_iff_rlp_monomorphisms_pre_boundary {X : SSet.{u}} [X.KanComplex]
    (n : ℕ) :
    IsHomotopyTruncated ((n : ℤ) - 2) X ↔
      (monomorphisms SSet.{u}).rlp ((pre (boundary n).ι).app X) := by
  rw [isHomotopyTruncated_iff_exists_simplex_extension]
  constructor
  · intro h
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨d⟩
    rw [← Arrow.PushoutProduct.hasLiftingProperty_mk_isTerminal_iff
      stdSimplex.isTerminalObj₀.{u}]
    refine (HasLiftingProperty.iff_of_arrow_iso_left
      (Subcomplex.unionProd.ιIso (boundary n) (boundary d)) _).1 ?_
    refine hasLiftingProperty_of_dim_le _ _ n (fun e he x ↦ ?_) (fun m hm ↦ ?_)
    · have hx : x ∈ ((boundary n).unionProd (boundary d)).obj _ :=
        (Subcomplex.mem_unionProd_iff _ _ x).2 (Or.inr (by
          rw [boundary_obj_eq_univ e n he]
          trivial))
      exact ⟨⟨x, hx⟩, rfl⟩
    · exact (hasLiftingProperty_boundary_iff m).2 (h m (by omega))
  · intro h m hm
    have hT : (monomorphisms SSet.{u}).rlp ((pre (boundary m).ι).app X) := by
      induction m, (show n ≤ m by omega) using Nat.le_induction with
      | base => exact h
      | succ m _ ih => exact rlp_pre_boundary_succ m (ih (by omega))
    have h₀ : IsInitial (∂Δ[0] : SSet.{u}) := by
      rw [boundary_zero]
      exact Subcomplex.isInitialBot
    have hl := hT (h₀.to Δ[0]) (by
      rw [h₀.hom_ext (h₀.to Δ[0]) (boundary 0).ι]
      exact monomorphisms.infer_property _)
    rw [← Arrow.PushoutProduct.hasLiftingProperty_mk_isTerminal_iff (X := X)
        stdSimplex.isTerminalObj₀.{u},
      Arrow.PushoutProduct.hasLiftingProperty_mk_isInitial_iff' h₀] at hl
    refine (hasLiftingProperty_boundary_iff m).1 ?_
    exact (HasLiftingProperty.iff_of_arrow_iso_right _ (Arrow.isoMk (pointCotensorNatIso.app X)
      (pointCotensorNatIso.app _) (pointCotensorNatIso.hom.naturality _).symm)).1 hl

/-- **HTT Lemma 5.5.6.17**, indexed by `n = k + 2`. A Kan complex is
`(n - 2)`-truncated exactly when its diagonal into `X^{∂Δ[n]}` is a simplicial
homotopy equivalence. -/
theorem isHomotopyTruncated_sub_two_iff_cotensorDiagonal {X : SSet.{u}} [X.KanComplex]
    (n : ℕ) :
    IsHomotopyTruncated ((n : ℤ) - 2) X ↔
      HasSimplicialHomotopyInverse (cotensorDiagonal (∂Δ[n] : SSet.{u}) X) := by
  rw [isHomotopyTruncated_iff_rlp_monomorphisms_pre_boundary,
    rlp_monomorphisms_iff_isIso_toKanHomotopyCategory_map_of_fibration,
    ← isIso_toKanHomotopyCategory_map_iff_of_kan, isIso_kan_cotensorDiagonal_boundary_iff]

/-- **HTT Lemma 5.5.6.17.** For `k ≥ -2`, a Kan complex `X` is `k`-truncated
exactly when the diagonal `X ⟶ X^{∂Δ[k+2]}` is a simplicial homotopy equivalence. -/
theorem isHomotopyTruncated_iff_cotensorDiagonal {X : SSet.{u}} [X.KanComplex] {k : ℤ}
    (hk : -2 ≤ k) :
    IsHomotopyTruncated k X ↔
      HasSimplicialHomotopyInverse (cotensorDiagonal (∂Δ[(k + 2).toNat] : SSet.{u}) X) := by
  rw [← isHomotopyTruncated_sub_two_iff_cotensorDiagonal, Int.toNat_of_nonneg (by omega),
    add_sub_cancel_right]

/-- Evaluation `X^K ⟶ X` at a vertex `v` of `K`. -/
def cotensorEvaluation {K : SSet.{u}} (v : (Δ[0] : SSet.{u}) ⟶ K) (X : SSet.{u}) :
    (ihom K).obj X ⟶ X :=
  (pre v).app X ≫ pointCotensorNatIso.hom.app X

/-- Evaluating a constant family at a vertex recovers the simplex, so `e ∘ δ = id`. -/
@[reassoc (attr := simp)]
theorem cotensorDiagonal_cotensorEvaluation {K : SSet.{u}} (v : (Δ[0] : SSet.{u}) ⟶ K)
    (X : SSet.{u}) : cotensorDiagonal K X ≫ cotensorEvaluation v X = 𝟙 X := by
  rw [cotensorEvaluation, cotensorDiagonal_pre_assoc, cotensorDiagonal_point_hom]

/-- The concluding form of the printed proof, with `n = k + 2`. Evaluation at a
vertex of `∂Δ[n]` is a trivial Kan fibration exactly when `X` is `k`-truncated. -/
theorem isHomotopyTruncated_sub_two_iff_rlp_monomorphisms_cotensorEvaluation {X : SSet.{u}}
    [X.KanComplex] {n : ℕ} (v : (Δ[0] : SSet.{u}) ⟶ ∂Δ[n]) :
    IsHomotopyTruncated ((n : ℤ) - 2) X ↔
      (monomorphisms SSet.{u}).rlp (cotensorEvaluation v X) := by
  have : Mono v := stdSimplex.isTerminalObj₀.mono_from v
  have : Fibration (cotensorEvaluation v X) := (fibration_iff _).2
    ((fibrations SSet.{u}).comp_mem _ _ (mem_fibrations _) ((fibrations SSet.{u}).of_isIso _))
  let F := toKanHomotopyCategory.{u}
  have h := congrArg F.map (cotensorDiagonal_cotensorEvaluation v X)
  rw [F.map_comp, F.map_id] at h
  rw [isHomotopyTruncated_sub_two_iff_cotensorDiagonal,
    ← isIso_toKanHomotopyCategory_map_iff_of_kan,
    rlp_monomorphisms_iff_isIso_toKanHomotopyCategory_map_of_fibration]
  constructor
  · intro
    rw [IsIso.eq_inv_of_hom_inv_id h]
    infer_instance
  · intro
    rw [IsIso.eq_inv_of_inv_hom_id h]
    infer_instance

end

end HigherToposTheory
