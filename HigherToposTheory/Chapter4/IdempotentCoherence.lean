module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.FundamentalGroupoidComparison
public import HigherToposTheory.Chapter1.SimplicialNerve
public import HigherToposTheory.Chapter4.Idempotents
public import HigherToposTheory.Chapter4.CoherentNerveUnitEquivalence
public import HigherToposTheory.Chapter4.InfinityColimitComparison
public import HigherToposTheory.Chapter5.CoherentNerveBoundaryFillers
import all HigherToposTheory.Chapter5.CoherentNerveBoundaryFillers
import all HigherToposTheory.Chapter1.CoherentBoundaryImage
import all HigherToposTheory.Chapter1.CoherentBoundaryPaths
import all HigherToposTheory.Chapter1.CubicalBoundaryLifting
import all HigherToposTheory.Chapter5.RealizedCoherentBoundary
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
public import LeanFormalizations.Quasicategories.SimplicialSquareGluing
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
public import HigherToposTheory.Chapter2.LeftAnodynePrism
import LeanFormalizations.Quasicategories.CoherentRelativeRetraction
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic

/-!
# The mapping-space triangle of a coherent idempotent

The forward implication of HTT Proposition 4.4.5.20 (April 2017, pp. 310–311),
in the coherent nerve model. The long Hom of the actual 3-simplex contains the
square whose sides are the four triangular faces, with the two upper sides
given by composition with the original edge. The endpoint-path calculation
generalizes the one in `Chapter4.IntervalIdempotentObstruction`.

For the converse, the endpoint of the realized boundary of a tetrahedron is
the boundary of a square. Its lower sides come from the two faces containing
the long edge. Its upper sides are the whiskerings of the other two faces.
Filling the prescribed tetrahedral boundary is equivalent to commutativity
of this square in the fundamental groupoid of its endpoint mapping space.
The square uses the two triangles from the pinned
`LeanFormalizations.Quasicategories.SimplicialSquareGluing` construction.

A prescribed mapping-space class gives an actual triangle in the coherent nerve.
Boundary-relative descent along the realization unit supplies a source triangle
with all three edges fixed and a prism from its image to the chosen representative.
The prism supplies three tetrahedra whose side faces are degeneracies of the
prescribed edges. Identity whiskering and the constant sides of their squares
identify the source triangle's class with the chosen class in the original
endpoint Hom.

The source proof uses its tetrahedron criterion for the four faces `σ'`, `σₙ`, `τₙ`,
and `τₙ₊₁` in faces 3, 2, 1, and 0. The two-cone argument continues on
printed p. 313 (PDF p. 331).
-/

@[expose] public section

open CategoryTheory Opposite SSet MonoidalCategory CartesianMonoidalCategory
open CategoryTheory.EnrichedCategory LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

variable {D : Type v} [Category.{u} D] [SimplicialCategory D]

/-- Composition of vertices of enriched mapping spaces, in diagram order. -/
def enrichedCompositionVertex {E : Type v} [EnrichedCategory SSet.{u} E] {x y z : E}
    (a : (x ⟶[SSet.{u}] y) _⦋0⦌) (b : (y ⟶[SSet.{u}] z) _⦋0⦌) :
    (x ⟶[SSet.{u}] z) _⦋0⦌ :=
  (eComp SSet.{u} x y z).app (op ⦋0⦌) (a, b)

/-- Composition of two paths in the enriched mapping spaces. -/
def enrichedCompositionEdge {E : Type v} [EnrichedCategory SSet.{u} E] {x y z : E}
    {a a' : (x ⟶[SSet.{u}] y) _⦋0⦌} {b b' : (y ⟶[SSet.{u}] z) _⦋0⦌}
    (f : Edge a a') (g : Edge b b') :
    Edge (enrichedCompositionVertex a b) (enrichedCompositionVertex a' b') :=
  (Edge.ofTruncated (f.toTruncated.tensor g.toTruncated)).map (eComp SSet.{u} x y z)

/-- The associator identifies the vertices for the two iterated composites. -/
theorem enrichedCompositionVertex_assoc {E : Type v} [EnrichedCategory SSet.{u} E]
    {w x y z : E}
    (a : (w ⟶[SSet.{u}] x) _⦋0⦌) (b : (x ⟶[SSet.{u}] y) _⦋0⦌)
    (c : (y ⟶[SSet.{u}] z) _⦋0⦌) :
    enrichedCompositionVertex (enrichedCompositionVertex a b) c =
      enrichedCompositionVertex a (enrichedCompositionVertex b c) :=
  congrArg (fun f ↦ f.app (op ⦋0⦌) ((a, b), c)) (e_assoc' SSet.{u} w x y z).symm

/-- Composition of two vertices of an enriched endomorphism space, in diagram order. -/
def enrichedEndomorphismComp {x : D} (a b : (x ⟶[SSet.{u}] x) _⦋0⦌) :
    (x ⟶[SSet.{u}] x) _⦋0⦌ :=
  enrichedCompositionVertex a b

/-- The edge obtained by applying enriched composition to a pair of edges. -/
def enrichedEndomorphismEdgeComp {x : D} {a b c d : (x ⟶[SSet.{u}] x) _⦋0⦌}
    (f : Edge a b) (g : Edge c d) :
    Edge (enrichedEndomorphismComp a c) (enrichedEndomorphismComp b d) :=
  enrichedCompositionEdge f g

/-- On vertices, the enriched associator is induced by the associator of the
cartesian product of simplicial sets. -/
theorem enrichedEndomorphismComp_assoc {x : D} (a b c : (x ⟶[SSet.{u}] x) _⦋0⦌) :
    enrichedEndomorphismComp (enrichedEndomorphismComp a b) c =
      enrichedEndomorphismComp a (enrichedEndomorphismComp b c) :=
  enrichedCompositionVertex_assoc a b c

/-- The product on the fundamental groupoid induced by enriched composition on
the Kan endomorphism space. The product comparison comes from Mathlib's monoidal
homotopy category functor. -/
def enrichedEndomorphismGroupoidComp (x : D) [((x ⟶[SSet.{u}] x) : SSet.{u}).KanComplex] :
    let M := (x ⟶[SSet.{u}] x)
    M.FundamentalGroupoid × M.FundamentalGroupoid ⥤ M.FundamentalGroupoid :=
  let M := (x ⟶[SSet.{u}] x)
  (fromFundamentalGroupoid M).prod (fromFundamentalGroupoid M) ⋙
    SSet.Truncated.HomotopyCategory.BinaryProduct.inverse
      ((SSet.truncation 2).obj M) ((SSet.truncation 2).obj M) ⋙
    SSet.mapHomotopyCategory (eComp SSet.{u} x x x) ⋙ toFundamentalGroupoid M

@[simp] theorem enrichedEndomorphismGroupoidComp_obj (x : D)
    [((x ⟶[SSet.{u}] x) : SSet.{u}).KanComplex] (a b : (x ⟶[SSet.{u}] x) _⦋0⦌) :
    (enrichedEndomorphismGroupoidComp x).obj (SSet.FundamentalGroupoid.mk a, SSet.FundamentalGroupoid.mk b) =
      SSet.FundamentalGroupoid.mk (enrichedEndomorphismComp a b) := rfl

set_option backward.isDefEq.respectTransparency false in
theorem enrichedEndomorphismGroupoidComp_map_homMk (x : D)
    [((x ⟶[SSet.{u}] x) : SSet.{u}).KanComplex]
    {a b c d : (x ⟶[SSet.{u}] x) _⦋0⦌} (f : Edge a b) (g : Edge c d) :
    (enrichedEndomorphismGroupoidComp x).map
        (Prod.mkHom (FundamentalGroupoid.homMk f) (FundamentalGroupoid.homMk g)) =
      FundamentalGroupoid.homMk (enrichedEndomorphismEdgeComp f g) := by
  change (toFundamentalGroupoid (x ⟶[SSet.{u}] x)).map
    ((SSet.mapHomotopyCategory (eComp SSet.{u} x x x)).map
      ((SSet.Truncated.HomotopyCategory.BinaryProduct.inverse _ _).map
        (Prod.mkHom ((fromFundamentalGroupoid _).map (FundamentalGroupoid.homMk f))
          ((fromFundamentalGroupoid _).map (FundamentalGroupoid.homMk g))))) = _
  rw [fromFundamentalGroupoid_map_homMk, fromFundamentalGroupoid_map_homMk]
  change (toFundamentalGroupoid (x ⟶[SSet.{u}] x)).map
    ((SSet.mapHomotopyCategory (eComp SSet.{u} x x x)).map
      ((SSet.Truncated.HomotopyCategory.BinaryProduct.inverse _ _).map
        (Prod.mkHom (SSet.Truncated.HomotopyCategory.homMk f.toTruncated)
          (SSet.Truncated.HomotopyCategory.homMk g.toTruncated)))) = _
  rw [SSet.Truncated.HomotopyCategory.BinaryProduct.inverse_map_mkHom_homMk_homMk]
  exact (congrArg (toFundamentalGroupoid (x ⟶[SSet.{u}] x)).map
      (SSet.mapHomotopyCategory_map_homMk (eComp SSet.{u} x x x)
        (Edge.ofTruncated (f.toTruncated.tensor g.toTruncated)))).trans
    (toFundamentalGroupoid_map_homMk _)

private abbrev Ord (n : ℕ) := ULift.{u} (Fin (n + 1))
private abbrev Thick (n : ℕ) := SimplicialThickening (Ord.{u} n)
private abbrev node {n : ℕ} (i : Fin (n + 1)) : Thick.{u} n := ⟨ULift.up i⟩
private abbrev Path {n : ℕ} (i j : Thick.{u} n) := i ⟶ j

private abbrev endpoint {n : ℕ} (i j : Fin (n + 1)) (h : i ≤ j) : Path (node.{u} i) (node j) :=
  thickeningEndpointPath _ _ h

private def fromEndpoint {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j)
    (p : Path (node.{u} i) (node j)) : endpoint i j h ⟶ p :=
  InducedCategory.homMk (homOfLE (by
    change {ULift.up i, ULift.up j} ⊆ p.I
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨p.left, p.right⟩))

private def carry {A : SSet.{u}} {x y x' y' : D} (hx : x = x') (hy : y = y')
    (f : A ⟶ (x ⟶[SSet.{u}] y)) : A ⟶ (x' ⟶[SSet.{u}] y') :=
  hx ▸ hy ▸ f

/-- The mapping-space point of the literal endomorphism edge of a coherent
nerve, evaluated on the endpoint path of the ordinal thickening of [1]. -/
@[no_expose] def coherentNerveEndomorphismPoint {x : D} (e : (SimplicialNerve D) _⦋1⦌)
    (h₀ : e.obj ⟨ULift.up 0⟩ = x) (h₁ : e.obj ⟨ULift.up 1⟩ = x) :
    (x ⟶[SSet.{u}] x) _⦋0⦌ :=
  (carry h₀ h₁ (e.map ⟨ULift.up 0⟩ ⟨ULift.up 1⟩)).app (op ⦋0⦌)
    (nerveEquiv.symm (endpoint (0 : Fin 2) 1 (by decide)))

private theorem carry_precomp {A B : SSet.{u}} {x y x' y' : D}
    (hx : x = x') (hy : y = y') (f : A ⟶ B) (g : B ⟶ (x ⟶[SSet.{u}] y)) :
    carry hx hy (f ≫ g) = f ≫ carry hx hy g := by
  subst x' y'
  rfl

private theorem carry_lift_comp {A : SSet.{u}} {x y z x' y' z' : D}
    (hx : x = x') (hy : y = y') (hz : z = z')
    (f : A ⟶ (x ⟶[SSet.{u}] y)) (g : A ⟶ (y ⟶[SSet.{u}] z)) :
    carry hx hz (lift f g ≫ eComp SSet.{u} x y z) =
      lift (carry hx hy f) (carry hy hz g) ≫ eComp SSet.{u} x' y' z' := by
  subst x' y' z'
  rfl

private abbrev action (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D) (n : ℕ) :
    EnrichedFunctor SSet.{u} (Thick.{u} n) D :=
  F.app (op ⦋n⦌) (idemChainE n)

private theorem action_reindex (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n m : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (hf : StrictMono f) :
    (SimplicialThickening.functor f.uliftMap).comp SSet.{u} (action F n) = action F m := by
  let θ := SimplexCategory.mkHom f
  let : Mono θ := SimplexCategory.mono_iff_injective.mpr hf.injective
  have hθ : (Idem : SSet.{max u v}).map θ.op (idemChainE n) = idemChainE m :=
    (idem_mem_nonDegenerate_iff _).1
      ((show NonDegenerateClosedUnderFaces (Idem : SSet.{max u v}) from
        fun _ i _ h ↦ idem_δ_mem_nonDegenerate i h).map_mono θ
          ((idem_mem_nonDegenerate_iff _).2 rfl))
  have h := F.naturality_apply θ.op (idemChainE n)
  rw [hθ] at h
  exact h.symm

private abbrev base (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D) :=
  (action F 0).obj (node 0)

private theorem action_obj (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n : ℕ} (i : Thick.{u} n) : (action F n).obj i = base F := by
  let f : Fin 1 →o Fin (n + 1) := ⟨fun _ ↦ i.as.down, fun _ _ _ ↦ le_rfl⟩
  exact congrArg (fun G : EnrichedFunctor SSet.{u} (Thick.{u} 0) D ↦ G.obj (node 0))
    (action_reindex F f (fun a b h ↦ by omega))

private def labelMap (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n : ℕ} (i j : Thick.{u} n) : nerve (Path i j) ⟶ (base F ⟶[SSet.{u}] base F) :=
  carry (action_obj F i) (action_obj F j) ((action F n).map i j)

private theorem carriedMap_congr {n : ℕ} {F G : EnrichedFunctor SSet.{u} (Thick.{u} n) D}
    (h : F = G) (i j : Thick.{u} n) {x : D}
    (hFi : F.obj i = x) (hFj : F.obj j = x) (hGi : G.obj i = x) (hGj : G.obj j = x) :
    carry hFi hFj (F.map i j) = carry hGi hGj (G.map i j) := by
  subst G
  rfl

private theorem labelMap_face (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n m : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (hf : StrictMono f)
    (i j : Thick.{u} m) :
    nerveMap (SimplicialThickening.functorMap f.uliftMap i j) ≫
        labelMap F ⟨f.uliftMap i.as⟩ ⟨f.uliftMap j.as⟩ = labelMap F i j := by
  unfold labelMap
  rw [← carry_precomp]
  exact carriedMap_congr (action_reindex F f hf) i j _ _ _ _

private theorem labelMap_comp (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n : ℕ} (i j k : Thick.{u} n) {A : SSet.{u}}
    (p : A ⟶ nerve (Path i j)) (q : A ⟶ nerve (Path j k)) :
    lift p q ≫ eComp SSet.{u} i j k ≫ labelMap F i k =
      lift (p ≫ labelMap F i j) (q ≫ labelMap F j k) ≫
        eComp SSet.{u} (base F) (base F) (base F) := by
  unfold labelMap
  rw [← Category.assoc, ← carry_precomp, Category.assoc, (action F n).map_comp,
    lift_map_assoc, carry_lift_comp, carry_precomp, carry_precomp]

private abbrev point (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n : ℕ} {i j : Thick.{u} n} (p : Path i j) :=
  (labelMap F i j).app (op ⦋0⦌) (nerveEquiv.symm p)

private abbrev pathSimplex (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n : ℕ} {i j : Thick.{u} n} {p q : Path i j} (w : p ⟶ q) :=
  (labelMap F i j).app (op ⦋1⦌) (ComposableArrows.mk₁ w)

private theorem point_face (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n m : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (hf : StrictMono f)
    (i j : Thick.{u} m) (p : Path i j) :
    point F ((SimplicialThickening.functorMap f.uliftMap i j).obj p) = point F p := by
  have h := congrArg (fun g ↦ g.app (op ⦋0⦌) (ComposableArrows.mk₀ p))
    (labelMap_face F f hf i j)
  change (labelMap F _ _).app _ ((nerveMap (SimplicialThickening.functorMap f.uliftMap i j)).app (op ⦋0⦌) (ComposableArrows.mk₀ p)) = _ at h
  rw [nerveMap_app_mk₀] at h
  exact h

private theorem pathSimplex_face (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n m : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (hf : StrictMono f)
    (i j : Thick.{u} m) {p q : Path i j} (w : p ⟶ q) :
    pathSimplex F ((SimplicialThickening.functorMap f.uliftMap i j).map w) = pathSimplex F w := by
  have h := congrArg (fun g ↦ g.app (op ⦋1⦌) (ComposableArrows.mk₁ w))
    (labelMap_face F f hf i j)
  change (labelMap F _ _).app _ ((nerveMap (SimplicialThickening.functorMap f.uliftMap i j)).app (op ⦋1⦌) (ComposableArrows.mk₁ w)) = _ at h
  rw [nerveMap_app_mk₁] at h
  exact h

private theorem labelMap_app_comp (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n : ℕ} (i j k : Thick.{u} n) {m : ℕ} (p : (nerve (Path i j)) _⦋m⦌)
    (q : (nerve (Path j k)) _⦋m⦌) :
    (labelMap F i k).app _ ((eComp SSet.{u} i j k).app (op ⦋m⦌) (p, q)) =
      (eComp SSet.{u} (base F) (base F) (base F)).app _
        ((labelMap F i j).app _ p, (labelMap F j k).app _ q) := by
  let a := SSet.yonedaEquiv.symm p
  let b := SSet.yonedaEquiv.symm q
  have ha : SSet.yonedaEquiv a = p := Equiv.apply_symm_apply _ _
  have hb : SSet.yonedaEquiv b = q := Equiv.apply_symm_apply _ _
  have h := congrArg (fun f ↦ f.app (op ⦋m⦌) (SSet.yonedaEquiv (𝟙 (Δ[m] : SSet.{u}))))
    (labelMap_comp F i j k a b)
  change (labelMap F i k).app _ ((eComp SSet.{u} i j k).app _
      (SSet.yonedaEquiv a, SSet.yonedaEquiv b)) =
    (eComp SSet.{u} (base F) (base F) (base F)).app _
      ((labelMap F i j).app _ (SSet.yonedaEquiv a),
        (labelMap F j k).app _ (SSet.yonedaEquiv b)) at h
  simpa only [ha, hb] using h

private theorem point_comp (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n : ℕ} {i j k : Thick.{u} n} (p : Path i j) (q : Path j k) :
    point F (p ≫ q) = enrichedEndomorphismComp (point F p) (point F q) := by
  have h := labelMap_app_comp F i j k (ComposableArrows.mk₀ p) (ComposableArrows.mk₀ q)
  rw [show (eComp SSet.{u} i j k).app (op ⦋0⦌) (ComposableArrows.mk₀ p, ComposableArrows.mk₀ q)
    = ComposableArrows.mk₀ (p ≫ q) from
      ComposableArrows.ext₀ rfl] at h
  exact h

private theorem pathSimplex_comp (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n : ℕ} {i j k : Thick.{u} n} {p p' : Path i j} {q q' : Path j k}
    (a : p ⟶ p') (b : q ⟶ q') :
    pathSimplex F ((SimplicialThickening.compFunctor i j k).map
      (show (p, q) ⟶ (p', q') from (a, b))) =
      (eComp SSet.{u} (base F) (base F) (base F)).app (op ⦋1⦌)
        (pathSimplex F a, pathSimplex F b) := by
  have h := labelMap_app_comp F i j k (ComposableArrows.mk₁ a) (ComposableArrows.mk₁ b)
  rw [show (eComp SSet.{u} i j k).app (op ⦋1⦌) (ComposableArrows.mk₁ a, ComposableArrows.mk₁ b)
    = ComposableArrows.mk₁ ((SimplicialThickening.compFunctor i j k).map
      (show (p, q) ⟶ (p', q') from (a, b))) from
        ComposableArrows.ext₁ rfl rfl (InducedCategory.hom_ext (Subsingleton.elim _ _))] at h
  exact h

private theorem pathSimplex_id (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n : ℕ} {i j : Thick.{u} n} (p : Path i j) :
    pathSimplex F (𝟙 p) = (SSet.Edge.id (point F p)).edge := by
  change ((nerve.edgeMk (𝟙 p)).map (labelMap F i j)).edge = _
  simpa only [nerve.edgeMk_id] using
    congrArg SSet.Edge.edge (SSet.Edge.map_id (nerveEquiv.symm p) (labelMap F i j))


private abbrev spine {n : ℕ} (i j k : Fin (n + 1)) (h : i ≤ j) (h' : j ≤ k) :
    Path (node.{u} i) (node k) :=
  endpoint i j h ≫ endpoint j k h'

private def edgeEmbedding {n : ℕ} (i j : Fin (n + 1)) (h : i < j) : Fin 2 →o Fin (n + 1) :=
  ⟨![i, j], (show StrictMono (![i, j] : Fin 2 → Fin (n + 1)) from by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all).monotone⟩

private def triangleEmbedding {n : ℕ} (i j k : Fin (n + 1)) (h : i < j) (h' : j < k) :
    Fin 3 →o Fin (n + 1) :=
  ⟨![i, j, k], (show StrictMono (![i, j, k] : Fin 3 → Fin (n + 1)) from by
    have h'' := h.trans h'
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all).monotone⟩

private theorem endpoint_map {n m : ℕ} (f : Fin (m + 1) →o Fin (n + 1))
    (i j : Fin (m + 1)) (h : i ≤ j) :
    (SimplicialThickening.functorMap f.uliftMap (node.{u} i) (node j)).obj (endpoint i j h) =
      endpoint (f i) (f j) (f.monotone h) := by
  apply SimplicialThickening.Path.ext
  change f.uliftMap '' {ULift.up i, ULift.up j} = {ULift.up (f i), ULift.up (f j)}
  rw [Set.image_insert_eq, Set.image_singleton]
  rfl

private theorem spine_map {n m : ℕ} (f : Fin (m + 1) →o Fin (n + 1))
    (i j k : Fin (m + 1)) (h : i ≤ j) (h' : j ≤ k) :
    (SimplicialThickening.functorMap f.uliftMap (node.{u} i) (node k)).obj (spine i j k h h') =
      spine (f i) (f j) (f k) (f.monotone h) (f.monotone h') := by
  have hu (a : Path (node.{u} i) (node j)) (b : Path (node.{u} j) (node k)) :
      (SimplicialThickening.functorMap f.uliftMap (node.{u} i) (node k)).obj (a ≫ b) =
        (SimplicialThickening.functorMap f.uliftMap (node.{u} i) (node j)).obj a ≫
          (SimplicialThickening.functorMap f.uliftMap (node.{u} j) (node k)).obj b := by
    apply SimplicialThickening.Path.ext
    exact Set.image_union f.uliftMap a.I b.I
  change _ = endpoint (f i) (f j) _ ≫ endpoint (f j) (f k) _
  rw [hu, endpoint_map, endpoint_map]
  rfl

private abbrev edgePoint (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D) :=
  point F (endpoint (0 : Fin 2) 1 (by decide))

private theorem point_endpoint (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n : ℕ} {i j : Fin (n + 1)} (h : i < j) :
    point F (endpoint i j h.le) = edgePoint F := by
  let f := edgeEmbedding i j h
  have hf : StrictMono f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f, edgeEmbedding]
  have hpt := point_face F f hf (node 0) (node 1) (endpoint (0 : Fin 2) 1 (by decide))
  rw [endpoint_map] at hpt
  exact hpt

private abbrev triangleSimplex (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D) :=
  pathSimplex F (fromEndpoint (by decide) (spine (0 : Fin 3) 1 2 (by decide) (by decide)))

private theorem pathSimplex_triangle (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n : ℕ} {i j k : Fin (n + 1)} (h : i < j) (h' : j < k) :
    pathSimplex F (fromEndpoint (h.trans h').le (spine i j k h.le h'.le)) = triangleSimplex F := by
  let f := triangleEmbedding i j k h h'
  have hf : StrictMono f := by
    have h'' := h.trans h'
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f, triangleEmbedding]
  let w := fromEndpoint (by decide) (spine (0 : Fin 3) 1 2 (by decide) (by decide))
  let T := SimplicialThickening.functorMap f.uliftMap (node.{u} 0) (node 2)
  have hs : T.obj (endpoint (0 : Fin 3) 2 (by decide)) = endpoint i k (h.trans h').le :=
    endpoint_map f 0 2 (by decide)
  have ht : T.obj (spine (0 : Fin 3) 1 2 (by decide) (by decide)) = spine i j k h.le h'.le :=
    spine_map f 0 1 2 (by decide) (by decide)
  have hh := pathSimplex_face F f hf (node 0) (node 2) w
  have hm : ComposableArrows.mk₁ (T.map w) =
      ComposableArrows.mk₁ (fromEndpoint (h.trans h').le (spine i j k h.le h'.le)) :=
    ComposableArrows.ext₁ hs ht (InducedCategory.hom_ext (Subsingleton.elim _ _))
  exact (congrArg (fun s ↦ (labelMap F (node i) (node k)).app (op ⦋1⦌) s) hm).symm.trans hh

private def pathEdge (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n : ℕ} {i j : Thick.{u} n} {p q : Path i j} (w : p ⟶ q) :
    Edge (point F p) (point F q) := (nerve.edgeMk w).map (labelMap F i j)

private theorem label_composite (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n : ℕ} {i j : Thick.{u} n} {p q r : Path i j} (a : p ⟶ q) (b : q ⟶ r) :
    FundamentalGroupoid.homMk (pathEdge F a) ≫ FundamentalGroupoid.homMk (pathEdge F b) =
      FundamentalGroupoid.homMk (pathEdge F (a ≫ b)) := by
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff a b (a ≫ b)).2 rfl
  exact (t.map (labelMap F i j)).homMk_comp


private theorem pathSimplex_of_path_eq (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D)
    {n : ℕ} {i j : Thick.{u} n} {p q p' q' : Path i j}
    (a : p ⟶ q) (b : p' ⟶ q') (hp : p = p') (hq : q = q') :
    pathSimplex F a = pathSimplex F b :=
  congrArg (fun s ↦ (labelMap F i j).app (op ⦋1⦌) s)
    (ComposableArrows.ext₁ hp hq (InducedCategory.hom_ext (Subsingleton.elim _ _)))

private theorem homMk_composite_of_path {M : SSet.{u}} {P : Type u} [Category P]
    (f : nerve P ⟶ M) {p q r : P} (a : p ⟶ q) (b : q ⟶ r)
    {x y z : M _⦋0⦌} (e : Edge x y) (e' : Edge y z) (e'' : Edge x z)
    (ha : e.edge = (f.app (op ⦋1⦌)) (ComposableArrows.mk₁ a))
    (hb : e'.edge = (f.app (op ⦋1⦌)) (ComposableArrows.mk₁ b))
    (hab : e''.edge = (f.app (op ⦋1⦌)) (ComposableArrows.mk₁ (a ≫ b))) :
    FundamentalGroupoid.homMk e ≫ FundamentalGroupoid.homMk e' =
      FundamentalGroupoid.homMk e'' := by
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff a b (a ≫ b)).2 rfl
  let t' := t.map f
  exact (show Edge.CompStruct e e' e'' from
    ⟨t'.simplex, t'.d₂.trans ha.symm, t'.d₀.trans hb.symm, t'.d₁.trans hab.symm⟩).homMk_comp

set_option backward.isDefEq.respectTransparency false in
private theorem homMk_comp_eqToHom {M : SSet.{u}} {p q r : M _⦋0⦌}
    (e : Edge p q) (f : Edge p r) (h : q = r) (he : e.edge = f.edge) :
    FundamentalGroupoid.homMk e ≫ eqToHom (congrArg (SSet.FundamentalGroupoid.mk (X := M)) h) =
      FundamentalGroupoid.homMk f := by
  subst r
  rw [Edge.ext he, eqToHom_refl, Category.comp_id]

private def triangleEdge (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D) :
    Edge (edgePoint F) (enrichedEndomorphismComp (edgePoint F) (edgePoint F)) := by
  let p := fromEndpoint (by decide) (spine (0 : Fin 3) 1 2 (by decide) (by decide))
  refine Edge.mk (pathEdge F p).edge ((pathEdge F p).src_eq.trans ?_) ((pathEdge F p).tgt_eq.trans ?_)
  · exact point_endpoint F (by decide : (0 : Fin 3) < 2)
  · rw [spine, point_comp, point_endpoint F (by decide : (0 : Fin 3) < 1),
      point_endpoint F (by decide : (1 : Fin 3) < 2)]

set_option backward.isDefEq.respectTransparency false in
private theorem triangleEdge_coherence (F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D) :
    let a := edgePoint F
    FundamentalGroupoid.homMk (enrichedEndomorphismEdgeComp (triangleEdge F) (Edge.id a)) ≫
        eqToHom (congrArg (SSet.FundamentalGroupoid.mk (X := base F ⟶[SSet.{u}] base F))
          (enrichedEndomorphismComp_assoc a a a)) =
      FundamentalGroupoid.homMk (enrichedEndomorphismEdgeComp (Edge.id a) (triangleEdge F)) := by
  dsimp only
  let a := edgePoint F
  let e := triangleEdge F
  let l := enrichedEndomorphismEdgeComp e (Edge.id a)
  let r := enrichedEndomorphismEdgeComp (Edge.id a) e
  let e₀₁ := endpoint (0 : Fin 4) 1 (by decide)
  let e₁₃ := endpoint (1 : Fin 4) 3 (by decide)
  let e₀₂ := endpoint (0 : Fin 4) 2 (by decide)
  let e₂₃ := endpoint (2 : Fin 4) 3 (by decide)
  let s₁₂₃ := spine (1 : Fin 4) 2 3 (by decide) (by decide)
  let s₀₁₂ := spine (0 : Fin 4) 1 2 (by decide) (by decide)
  let s₀₁₃ := spine (0 : Fin 4) 1 3 (by decide) (by decide)
  let s₀₂₃ := spine (0 : Fin 4) 2 3 (by decide) (by decide)
  let u₁ := fromEndpoint (by decide) s₀₁₃
  let u₂ := fromEndpoint (by decide) s₀₂₃
  let v₁ := (SimplicialThickening.compFunctor (node 0) (node 1) (node 3)).map
    (show (e₀₁, e₁₃) ⟶ (e₀₁, s₁₂₃) from (𝟙 e₀₁, fromEndpoint (by decide) s₁₂₃))
  let v₂ := (SimplicialThickening.compFunctor (node 0) (node 2) (node 3)).map
    (show (e₀₂, e₂₃) ⟶ (s₀₁₂, e₂₃) from (fromEndpoint (by decide) s₀₁₂, 𝟙 e₂₃))
  have ha : s₀₁₂ ≫ e₂₃ = e₀₁ ≫ s₁₂₃ := Category.assoc _ _ _
  let v₂' := v₂ ≫ eqToHom ha
  have h₁ : pathSimplex F u₁ = e.edge :=
    pathSimplex_triangle F (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 3)
  have h₂ : pathSimplex F u₂ = e.edge :=
    pathSimplex_triangle F (by decide : (0 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3)
  have hr : pathSimplex F v₁ = r.edge := by
    unfold v₁
    rw [pathSimplex_comp, pathSimplex_id, pathSimplex_triangle F
      (by decide : (1 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3)]
    change (eComp SSet.{u} (base F) (base F) (base F)).app (op ⦋1⦌)
      ((Edge.id (point F e₀₁)).edge, e.edge) = r.edge
    rw [point_endpoint F (by decide : (0 : Fin 4) < 1)]
    rfl
  have hl : pathSimplex F v₂ = l.edge := by
    unfold v₂
    rw [pathSimplex_comp, pathSimplex_id, pathSimplex_triangle F
      (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2)]
    change (eComp SSet.{u} (base F) (base F) (base F)).app (op ⦋1⦌)
      (e.edge, (Edge.id (point F e₂₃)).edge) = l.edge
    rw [point_endpoint F (by decide : (2 : Fin 4) < 3)]
    rfl
  let l' : Edge (enrichedEndomorphismComp a a)
      (enrichedEndomorphismComp a (enrichedEndomorphismComp a a)) :=
    Edge.mk l.edge l.src_eq (l.tgt_eq.trans (enrichedEndomorphismComp_assoc a a a))
  have hl' : pathSimplex F v₂' = l'.edge :=
    (pathSimplex_of_path_eq F v₂' v₂ rfl ha.symm).trans hl
  have heq : u₁ ≫ v₁ = u₂ ≫ v₂' := InducedCategory.hom_ext (Subsingleton.elim _ _)
  let diag := pathEdge F (u₁ ≫ v₁)
  have hs : point F (endpoint (0 : Fin 4) 3 (by decide)) = a :=
    point_endpoint F (by decide : (0 : Fin 4) < 3)
  have ht : point F (e₀₁ ≫ s₁₂₃) = enrichedEndomorphismComp a (enrichedEndomorphismComp a a) := by
    dsimp only [s₁₂₃, spine]
    rw [point_comp, point_comp, point_endpoint F (by decide : (0 : Fin 4) < 1),
      point_endpoint F (by decide : (1 : Fin 4) < 2),
      point_endpoint F (by decide : (2 : Fin 4) < 3)]
  let diag' : Edge a (enrichedEndomorphismComp a (enrichedEndomorphismComp a a)) :=
    Edge.mk diag.edge (diag.src_eq.trans hs) (diag.tgt_eq.trans ht)
  have hR := homMk_composite_of_path (labelMap F (node 0) (node 3)) u₁ v₁ e r diag'
    h₁.symm hr.symm rfl
  have hL := homMk_composite_of_path (labelMap F (node 0) (node 3)) u₂ v₂' e l' diag'
    h₂.symm hl'.symm (congrArg (pathSimplex F) heq)
  have hcancel : FundamentalGroupoid.homMk l' = FundamentalGroupoid.homMk r :=
    (cancel_epi (FundamentalGroupoid.homMk e)).1 (hL.trans hR.symm)
  exact (homMk_comp_eqToHom l l' (enrichedEndomorphismComp_assoc a a a) rfl).trans hcancel


set_option backward.isDefEq.respectTransparency false in
/-- The condition on the isomorphism from [e] to [e] ∘ [e] in HTT Proposition
4.4.5.20. Both whiskerings use the product induced by enriched composition. -/
def HasCoherentIdempotentTriangle {x : D} [((x ⟶[SSet.{u}] x) : SSet.{u}).KanComplex]
    (a : (x ⟶[SSet.{u}] x) _⦋0⦌) : Prop :=
  let p := SSet.FundamentalGroupoid.mk a
  let q := SSet.FundamentalGroupoid.mk (enrichedEndomorphismComp a a)
  let comp := enrichedEndomorphismGroupoidComp x
  ∃ h : p ≅ q,
    comp.map (Prod.mkHom h.hom (𝟙 p)) ≫
        eqToHom (congrArg (SSet.FundamentalGroupoid.mk (X := x ⟶[SSet.{u}] x))
          (enrichedEndomorphismComp_assoc a a a)) =
      comp.map (Prod.mkHom (𝟙 p) h.hom)

set_option backward.isDefEq.respectTransparency false in
/-- The forward implication of HTT Proposition 4.4.5.20 in the coherent nerve.
The isomorphism is the class of the long Hom edge of the nondegenerate
2-simplex of Idem. The associator identifies the two iterated compositions. -/
theorem exists_coherentNerveEndomorphismIso_of_idem_extension {x : D}
    [((x ⟶[SSet.{u}] x) : SSet.{u}).KanComplex]
    (e : (SimplicialNerve D) _⦋1⦌) (h₀ : e.obj ⟨ULift.up 0⟩ = x) (h₁ : e.obj ⟨ULift.up 1⟩ = x)
    (he : ∃ F : (Idem : SSet.{max u v}) ⟶ SimplicialNerve D,
      SSet.yonedaEquiv.symm (idemChainE 1) ≫ F = SSet.yonedaEquiv.symm e) :
    HasCoherentIdempotentTriangle (coherentNerveEndomorphismPoint e h₀ h₁) := by
  obtain ⟨F, hF⟩ := he
  have heq : action F 1 = e := by
    have h := congrArg SSet.yonedaEquiv hF
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h
  subst e
  have hx : x = base F := h₀.symm.trans (action_obj F (node 0))
  subst hx
  change ∃ h : SSet.FundamentalGroupoid.mk (edgePoint F) ≅
      SSet.FundamentalGroupoid.mk (enrichedEndomorphismComp (edgePoint F) (edgePoint F)), _
  refine ⟨asIso (SSet.FundamentalGroupoid.homMk (triangleEdge F)), ?_⟩
  let p := SSet.FundamentalGroupoid.mk (edgePoint F)
  let h := SSet.FundamentalGroupoid.homMk (triangleEdge F)
  change (enrichedEndomorphismGroupoidComp (base F)).map (Prod.mkHom h (𝟙 p)) ≫ _ =
    (enrichedEndomorphismGroupoidComp (base F)).map (Prod.mkHom (𝟙 p) h)
  rw [← SSet.FundamentalGroupoid.homMk_id (edgePoint F),
    enrichedEndomorphismGroupoidComp_map_homMk, enrichedEndomorphismGroupoidComp_map_homMk]
  exact triangleEdge_coherence F

/-- Objects of the singular enrichment in the Book's coherent realization model. -/
abbrev coherentRealizationMappingCategory (C : SSet.{u}) :=
  ForgetEnrichment SSet.{u} (singularEnrichment (topologicalCoherentRealization.obj C))

/-- The object of the coherent realization model corresponding to the actual vertex. -/
def coherentRealizationMappingObject {C : SSet.{u}} (x : C _⦋0⦌) :
    coherentRealizationMappingCategory C :=
  ((topologicalCoherentRealizationAdjunction.unit.app C).app (op ⦋0⦌) x).obj
    ⟨ULift.up 0⟩

instance {C : SSet.{u}} (x : C _⦋0⦌) :
    (coherentRealizationMappingObject x ⟶[SSet.{u}] coherentRealizationMappingObject x).KanComplex :=
  singularEnrichmentHom_kanComplex _ _ _

private theorem realizationEdge_endpoint {C : SSet.{u}} {x : C _⦋0⦌} (e : Edge x x)
    (i : Fin 2) :
    ((topologicalCoherentRealizationAdjunction.unit.app C).app (op ⦋1⦌) e.edge).obj
      ⟨ULift.up i⟩ = coherentRealizationMappingObject x := by
  let η := topologicalCoherentRealizationAdjunction.unit.app C
  have face (d : Fin 2) :
      (((topologicalNerve (topologicalCoherentRealization.obj C)).δ d (η.app (op ⦋1⦌) e.edge))).obj
        ⟨ULift.up 0⟩ = (η.app (op ⦋0⦌) (C.δ d e.edge)).obj ⟨ULift.up 0⟩ :=
    congrArg (fun v : (topologicalNerve (topologicalCoherentRealization.obj C)) _⦋0⦌ ↦
      v.obj ⟨ULift.up 0⟩) (η.naturality_apply (SimplexCategory.δ d).op e.edge).symm
  fin_cases i
  · exact (face 1).trans (congrArg coherentRealizationMappingObject e.src_eq)
  · exact (face 0).trans (congrArg coherentRealizationMappingObject e.tgt_eq)

/-- The point representing the actual edge in the Book's coherent realization
model of the endomorphism space. -/
@[no_expose] def coherentRealizationEndomorphismPoint {C : SSet.{u}} {x : C _⦋0⦌} (e : Edge x x) :
    (coherentRealizationMappingObject x ⟶[SSet.{u}] coherentRealizationMappingObject x) _⦋0⦌ :=
  coherentNerveEndomorphismPoint
    ((topologicalCoherentRealizationAdjunction.unit.app C).app (op ⦋1⦌) e.edge)
    (realizationEdge_endpoint e 0) (realizationEdge_endpoint e 1)

set_option backward.isDefEq.respectTransparency false in
/-- An actual extension of an edge to Idem gives the coherent isomorphism
in the endomorphism mapping groupoid of the canonical coherent realization
model. The realization unit is a categorical equivalence by
`topologicalCoherentRealizationUnit_isCategoricalEquivalence`. -/
theorem hasCoherentIdempotentTriangle_of_idem_extension {C : SSet.{u}} {x : C _⦋0⦌}
    (e : Edge x x) (he : ∃ F : (Idem : SSet.{u}) ⟶ C,
      SSet.yonedaEquiv.symm (idemChainE 1) ≫ F = SSet.yonedaEquiv.symm e.edge) :
    HasCoherentIdempotentTriangle (coherentRealizationEndomorphismPoint e) := by
  obtain ⟨F, hF⟩ := he
  let η := topologicalCoherentRealizationAdjunction.unit.app C
  apply exists_coherentNerveEndomorphismIso_of_idem_extension
  refine ⟨F ≫ η, ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, ← Category.assoc, hF, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply]
  rfl


open LeanFormalizations.Quasicategories.SimplicialSquareGluing in
/-- Recover the literal square in the Kan mapping space from the equality
of the two composites. The four actual boundary edges are retained. -/
theorem exists_mappingSpaceSquare_of_fundamentalGroupoid_commutes {M : SSet.{u}} [M.KanComplex]
    {a b c d : M _⦋0⦌} (f : Edge a b) (g : Edge b d) (h : Edge a c) (k : Edge c d)
    (hc : SSet.FundamentalGroupoid.homMk f ≫ SSet.FundamentalGroupoid.homMk g =
      SSet.FundamentalGroupoid.homMk h ≫ SSet.FundamentalGroupoid.homMk k) :
    ∃ s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ M,
      SSet.ι₀ ≫ s = SSet.yonedaEquiv.symm f.edge ∧
      leftCylinderEndpoint 1 Δ[1] ≫ s = SSet.yonedaEquiv.symm g.edge ∧
      leftCylinderEndpoint 0 Δ[1] ≫ s = SSet.yonedaEquiv.symm h.edge ∧
      SSet.ι₁ ≫ s = SSet.yonedaEquiv.symm k.edge := by
  let H := fromFundamentalGroupoid M
  have hc' := congrArg H.map hc
  simp only [Functor.map_comp, fromFundamentalGroupoid_map_homMk, H] at hc'
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom
    (SSet.HomotopyCategory.homMk f ≫ SSet.HomotopyCategory.homMk g)
  obtain ⟨t₁⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq he.symm
  obtain ⟨t₂⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq (hc'.symm.trans he.symm)
  let v₁ := SSet.yonedaEquiv.symm t₁.simplex
  let v₂ := SSet.yonedaEquiv.symm t₂.simplex
  have hv : stdSimplex.δ 1 ≫ v₁ = stdSimplex.δ 1 ≫ v₂ := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, t₁.d₁, t₂.d₁]
  refine ⟨glue v₁ v₂ hv, ?_, ?_, ?_, ?_⟩
  · rw [horizontal0_glue, stdSimplex.δ_comp_yonedaEquiv_symm, t₁.d₂]
  · rw [vertical1_glue, stdSimplex.δ_comp_yonedaEquiv_symm, t₁.d₀]
  · rw [vertical0_glue, stdSimplex.δ_comp_yonedaEquiv_symm, t₂.d₂]
  · rw [horizontal1_glue, stdSimplex.δ_comp_yonedaEquiv_symm, t₂.d₀]


open LeanFormalizations.Quasicategories.SimplicialSquareGluing in
set_option backward.isDefEq.respectTransparency false in
/-- The coherent isomorphism supplies the literal square in the endomorphism
space. Its lower edges are the same representative of the isomorphism, and
its upper edges are the two whiskerings of that representative. -/
theorem exists_mappingSpaceSquare_of_coherentIdempotentTriangle {x : D}
    [((x ⟶[SSet.{u}] x) : SSet.{u}).KanComplex] {a : (x ⟶[SSet.{u}] x) _⦋0⦌}
    (h : HasCoherentIdempotentTriangle a) :
    ∃ (t : Edge a (enrichedEndomorphismComp a a))
      (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (x ⟶[SSet.{u}] x)),
      SSet.ι₀ ≫ s = SSet.yonedaEquiv.symm t.edge ∧
      leftCylinderEndpoint 1 Δ[1] ≫ s =
        SSet.yonedaEquiv.symm (enrichedEndomorphismEdgeComp t (Edge.id a)).edge ∧
      leftCylinderEndpoint 0 Δ[1] ≫ s = SSet.yonedaEquiv.symm t.edge ∧
      SSet.ι₁ ≫ s =
        SSet.yonedaEquiv.symm (enrichedEndomorphismEdgeComp (Edge.id a) t).edge := by
  let M := (x ⟶[SSet.{u}] x)
  obtain ⟨j, hj⟩ := h
  obtain ⟨t, ht⟩ := exists_edge_of_homotopyCategory_hom ((fromFundamentalGroupoid M).map j.hom)
  have hF : fromFundamentalGroupoid M ⋙ toFundamentalGroupoid M = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor (homotopyCategoryIsoFundamentalGroupoid M).inv_hom_id
  have ht' : SSet.FundamentalGroupoid.homMk t = j.hom := by
    have he : (fromFundamentalGroupoid M).map (SSet.FundamentalGroupoid.homMk t) =
        (fromFundamentalGroupoid M).map j.hom :=
      (fromFundamentalGroupoid_map_homMk t).trans ht
    have h₁ := CategoryTheory.Functor.congr_hom hF (SSet.FundamentalGroupoid.homMk t)
    have h₂ := CategoryTheory.Functor.congr_hom hF j.hom
    change (toFundamentalGroupoid M).map
      ((fromFundamentalGroupoid M).map (SSet.FundamentalGroupoid.homMk t)) =
        eqToHom (rfl : SSet.FundamentalGroupoid.mk a = _) ≫
          SSet.FundamentalGroupoid.homMk t ≫ eqToHom (rfl : _ = _) at h₁
    change (toFundamentalGroupoid M).map ((fromFundamentalGroupoid M).map j.hom) =
      eqToHom (rfl : SSet.FundamentalGroupoid.mk a = _) ≫ j.hom ≫ eqToHom (rfl : _ = _) at h₂
    rw [he] at h₁
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h₁.symm.trans h₂
  let l := enrichedEndomorphismEdgeComp t (Edge.id a)
  let r := enrichedEndomorphismEdgeComp (Edge.id a) t
  let l' : Edge (enrichedEndomorphismComp a a)
      (enrichedEndomorphismComp a (enrichedEndomorphismComp a a)) :=
    Edge.mk l.edge l.src_eq (l.tgt_eq.trans (enrichedEndomorphismComp_assoc a a a))
  change (enrichedEndomorphismGroupoidComp x).map
      (Prod.mkHom j.hom (𝟙 (SSet.FundamentalGroupoid.mk a))) ≫ _ =
    (enrichedEndomorphismGroupoidComp x).map (Prod.mkHom (𝟙 (SSet.FundamentalGroupoid.mk a)) j.hom) at hj
  rw [← ht', ← SSet.FundamentalGroupoid.homMk_id a, enrichedEndomorphismGroupoidComp_map_homMk,
    enrichedEndomorphismGroupoidComp_map_homMk] at hj
  have hl : SSet.FundamentalGroupoid.homMk l' = SSet.FundamentalGroupoid.homMk r :=
    (homMk_comp_eqToHom l l' (enrichedEndomorphismComp_assoc a a a) rfl).symm.trans hj
  obtain ⟨s, hs⟩ := exists_mappingSpaceSquare_of_fundamentalGroupoid_commutes t l' t r
    (congrArg (SSet.FundamentalGroupoid.homMk t ≫ ·) hl)
  exact ⟨t, s, hs⟩


open MorphismProperty CartesianMonoidalCategory in
/-- A full boundary can be lifted across a categorical equivalence of
quasicategories, together with a coherent homotopy to the specified target
simplex that is constant on the prescribed boundary. -/
theorem exists_simplex_filling_boundary_with_coherentHomotopy
    {C Q : SSet.{u}} [C.Quasicategory] [Q.Quasicategory]
    {f : C ⟶ Q} (hf : SimplicialMap.IsCategoricalEquivalence f)
    {n : ℕ} (b : (∂Δ[n] : SSet.{u}) ⟶ C) (t : (Δ[n] : SSet.{u}) ⟶ Q)
    (ht : (boundary n).ι ≫ t = b ≫ f) :
    ∃ s : (Δ[n] : SSet.{u}) ⟶ C, (boundary n).ι ≫ s = b ∧
      ∃ H : (Δ[n] : SSet.{u}) ⊗ coherentIso.{u} ⟶ Q,
        lift (𝟙 (Δ[n] : SSet.{u})) (SSet.const coherentIso.x₀) ≫ H = s ≫ f ∧
        lift (𝟙 (Δ[n] : SSet.{u})) (SSet.const coherentIso.x₁) ≫ H = t ∧
        ((boundary n).ι ▷ coherentIso.{u}) ≫ H = fst _ _ ≫ b ≫ f := by
  let F := factorizationData (monomorphisms SSet.{u}) trivialKanFibrations f
  have hp : (monomorphisms SSet.{u}).rlp F.p := by
    rw [SSet.rlp_monomorphisms]
    exact F.hp
  let : InnerFibration F.p := ⟨fun _ _ j hj ↦ hp j (innerHornInclusions_le_monomorphisms j hj)⟩
  let : F.Z.Quasicategory := quasicategory_of_innerFibration F.p
  have hcomp : SimplicialMap.IsCategoricalEquivalence (F.i ≫ F.p) := by
    rw [F.fac]
    exact hf
  have hi := (SimplicialMap.IsCategoricalEquivalence.of_rlp_monomorphisms hp).of_postcomp hcomp
  obtain ⟨r, hr, H, h₀, h₁, hH⟩ := exists_coherentDeformationRetraction_of_categoricalAnodyneExtension
    (show categoricalAnodyneExtensions F.i from ⟨F.hi, hi.categoricalEquivalences⟩)
  have sq : CommSq (b ≫ F.i) (boundary n).ι F.p t := by
    constructor
    rw [Category.assoc, F.fac, ht]
  obtain ⟨l⟩ := ((hp _ (inferInstance : Mono (boundary n).ι)).sq_hasLift sq).exists_lift
  refine ⟨l.l ≫ r, by rw [← Category.assoc, l.fac_left, Category.assoc, hr, Category.comp_id],
    (l.l ▷ coherentIso.{u}) ≫ H ≫ F.p, ?_, ?_, ?_⟩
  · have h : lift l.l (SSet.const coherentIso.x₀) =
        l.l ≫ lift (𝟙 F.Z) (SSet.const coherentIso.x₀) := by simp [SSet.comp_const]
    rw [lift_whiskerRight_assoc, Category.id_comp, h, Category.assoc, reassoc_of% h₀,
      Category.assoc, F.fac]
  · have h : lift l.l (SSet.const coherentIso.x₁) =
        l.l ≫ lift (𝟙 F.Z) (SSet.const coherentIso.x₁) := by simp [SSet.comp_const]
    rw [lift_whiskerRight_assoc, Category.id_comp, h, Category.assoc, reassoc_of% h₁, l.fac_right]
  · rw [← comp_whiskerRight_assoc, l.fac_left, comp_whiskerRight_assoc,
      reassoc_of% hH, whiskerRight_fst_assoc, F.fac]


open CoherentNerveBoundaryFillers in
/-- Filling the actual simplex boundary in a quasicategory is equivalent to
filling its endpoint cubical boundary in the canonical coherent nerve model.
For the compatibility of the two cones in HTT Proposition 4.4.5.20, take
m = 2 and let the fixed boundary consist of their four prescribed faces. -/
theorem exists_simplex_filling_boundary_iff_coherentRealization_cube
    {C : SSet.{u}} [C.Quasicategory] {m : ℕ} (b : (∂Δ[m + 1] : SSet.{u}) ⟶ C) :
    (∃ s : (Δ[m + 1] : SSet.{u}) ⟶ C, (boundary (m + 1)).ι ≫ s = b) ↔
      Nonempty (CubeFillers (D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C))
        (b ≫ topologicalCoherentRealizationAdjunction.unit.app C)) := by
  let η := topologicalCoherentRealizationAdjunction.unit.app C
  let : ((topologicalCoherentRealization ⋙ topologicalNerveFunctor).obj C).Quasicategory :=
    topologicalNerve_quasicategory _
  let E := fillerEquiv (D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C))
    (b ≫ η)
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨E ⟨s ≫ η, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ η) hs)⟩⟩
  · rintro ⟨t⟩
    obtain ⟨s, hs, _⟩ := exists_simplex_filling_boundary_with_coherentHomotopy (C := C)
      (topologicalCoherentRealizationUnit_isCategoricalEquivalence C) b (E.symm t).val (E.symm t).prop
    exact ⟨s, hs⟩


section Triangle

open CoherentNerveBoundaryFillers

/-- An endpoint of the actual interval in the long Hom of a triangle.
The face index `1` selects the direct edge and `0` selects the composite. -/
@[no_expose] def coherentNerveTriangleEndpoint {D : SmallSimplicialCategory.{u}}
    (b : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 2) :
    (endpointHom b) _⦋0⦌ :=
  SSet.yonedaEquiv (boundary.ι i ≫ simplicialIntervalCubeBoundaryIso.hom ≫ endpointBoundaryMap b)

/-- The edge in the boundary's long Hom represented by a literal triangle. -/
@[no_expose] def coherentNerveTriangleEdge {D : SmallSimplicialCategory.{u}}
    (b : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (t : NerveFillers b) :
    Edge (coherentNerveTriangleEndpoint b 1) (coherentNerveTriangleEndpoint b 0) := by
  let p := simplicialIntervalCubeIso.hom ≫ (endpointFiller b t).val
  have h (i : Fin 2) : stdSimplex.δ i ≫ p =
      boundary.ι i ≫ simplicialIntervalCubeBoundaryIso.hom ≫ endpointBoundaryMap b := by
    rw [← boundary.ι_ι, Category.assoc, ← Category.assoc (boundary 1).ι,
      ← simplicialIntervalCubeBoundaryIso_ι, Category.assoc, (endpointFiller b t).prop]
  refine ⟨SSet.yonedaEquiv p, ?_, ?_⟩
  · change (endpointHom b).δ 1 (SSet.yonedaEquiv p) = coherentNerveTriangleEndpoint b 1
    have hh := congrArg SSet.yonedaEquiv (h 1)
    rw [← Equiv.symm_apply_apply SSet.yonedaEquiv p, stdSimplex.δ_comp_yonedaEquiv_symm,
      Equiv.apply_symm_apply] at hh
    simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, coherentNerveTriangleEndpoint] using hh
  · change (endpointHom b).δ 0 (SSet.yonedaEquiv p) = coherentNerveTriangleEndpoint b 0
    have hh := congrArg SSet.yonedaEquiv (h 0)
    rw [← Equiv.symm_apply_apply SSet.yonedaEquiv p, stdSimplex.δ_comp_yonedaEquiv_symm,
      Equiv.apply_symm_apply] at hh
    simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, coherentNerveTriangleEndpoint] using hh

private theorem exists_triangle_of_edge {D : SmallSimplicialCategory.{u}}
    (b : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D)
    (e : Edge (coherentNerveTriangleEndpoint b 1) (coherentNerveTriangleEndpoint b 0)) :
    ∃ t : NerveFillers b, coherentNerveTriangleEdge b t = e := by
  let p := SSet.yonedaEquiv.symm e.edge
  have hp : (boundary 1).ι ≫ p = simplicialIntervalCubeBoundaryIso.hom ≫ endpointBoundaryMap b := by
    apply boundary.hom_ext
    intro i
    rw [boundary.ι_ι_assoc]
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
    fin_cases i
    · exact e.tgt_eq
    · exact e.src_eq
  let g : CubeFillers b := ⟨simplicialIntervalCubeIso.inv ≫ p, by
    apply (cancel_epi simplicialIntervalCubeBoundaryIso.hom).1
    rw [← Category.assoc, simplicialIntervalCubeBoundaryIso_ι, Category.assoc, Iso.hom_inv_id_assoc, hp]⟩
  let t := (fillerEquiv b).symm g
  refine ⟨t, ?_⟩
  apply Edge.ext
  change SSet.yonedaEquiv (simplicialIntervalCubeIso.hom ≫ (endpointFiller b t).val) = e.edge
  have ht : endpointFiller b t = g := (fillerEquiv_apply b t).symm.trans
    ((fillerEquiv b).apply_symm_apply g)
  rw [ht]
  change SSet.yonedaEquiv (simplicialIntervalCubeIso.hom ≫ simplicialIntervalCubeIso.inv ≫ p) = e.edge
  rw [Iso.hom_inv_id_assoc, Equiv.apply_symm_apply]

/-- Every class between the two prescribed long-Hom endpoints is represented
by a triangle with the entire prescribed boundary in the coherent nerve. -/
theorem exists_coherentNerveTriangle_of_class {D : SmallSimplicialCategory.{u}}
    (b : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) [(endpointHom b).KanComplex]
    (h : SSet.FundamentalGroupoid.mk (coherentNerveTriangleEndpoint b 1) ⟶
      SSet.FundamentalGroupoid.mk (coherentNerveTriangleEndpoint b 0)) :
    ∃ t : NerveFillers b, SSet.FundamentalGroupoid.homMk (coherentNerveTriangleEdge b t) = h := by
  obtain ⟨e, rfl⟩ := fundamentalGroupoid_homMk_surjective h
  obtain ⟨t, ht⟩ := exists_triangle_of_edge b e
  exact ⟨t, congrArg SSet.FundamentalGroupoid.homMk ht⟩

/-- In the canonical model the boundary's long Hom is the enriched Hom
between the images of its literal first and last vertices. -/
theorem coherentRealizationTriangleEndpointHom_eq {C : SSet.{u}}
    (b : (∂Δ[2] : SSet.{u}) ⟶ C) :
    endpointHom (D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C))
      (b ≫ topologicalCoherentRealizationAdjunction.unit.app C) =
    (coherentRealizationMappingObject (b.app (op ⦋0⦌) (boundaryPoint 1 0)) ⟶[SSet.{u}]
      coherentRealizationMappingObject (b.app (op ⦋0⦌) (boundaryPoint 1 2))) := by
  let D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C)
  let b' : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D :=
    b ≫ topologicalCoherentRealizationAdjunction.unit.app C
  exact congrArg₂ (fun x y : D ↦ x ⟶[SSet.{u}] y)
    (boundaryAdjunct_obj b' 0) (boundaryAdjunct_obj b' (Fin.last 2))


open CartesianMonoidalCategory in
/-- A class with the prescribed endpoints in the canonical mapping Hom has a
coherent-nerve triangle representative. The source has a triangle with the
same prescribed three edges whose image is homotopic to that representative
relative to the full boundary. -/
theorem exists_triangle_with_coherentRealization_representative
    {C : SSet.{u}} [C.Quasicategory] (b : (∂Δ[2] : SSet.{u}) ⟶ C)
    (h : let b' := b ≫ topologicalCoherentRealizationAdjunction.unit.app C
      SSet.FundamentalGroupoid.mk (coherentNerveTriangleEndpoint
        (D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C)) b' 1) ⟶
      SSet.FundamentalGroupoid.mk (coherentNerveTriangleEndpoint
        (D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C)) b' 0)) :
    let η := topologicalCoherentRealizationAdjunction.unit.app C
    let b' := b ≫ η
    ∃ (s : (Δ[2] : SSet.{u}) ⟶ C) (_ : (boundary 2).ι ≫ s = b)
        (t : NerveFillers (D := cgSingularEnrichmentFunctor.obj
          (topologicalCoherentRealization.obj C)) b'),
      SSet.FundamentalGroupoid.homMk (coherentNerveTriangleEdge
        (D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C)) b' t) = h ∧
      ∃ H : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ _,
        SSet.ι₀ ≫ H = s ≫ η ∧ SSet.ι₁ ≫ H = t.val ∧
        ((boundary 2).ι ▷ (Δ[1] : SSet.{u})) ≫ H = fst _ _ ≫ b' := by
  let η := topologicalCoherentRealizationAdjunction.unit.app C
  let D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C)
  let : ((topologicalCoherentRealization ⋙ topologicalNerveFunctor).obj C).Quasicategory :=
    topologicalNerve_quasicategory _
  let b' : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D := b ≫ η
  let : (endpointHom b').KanComplex := singularEnrichmentHom_kanComplex _ _ _
  obtain ⟨t, ht⟩ := exists_coherentNerveTriangle_of_class b' h
  obtain ⟨s, hs, H, h₀, h₁, hbd⟩ := exists_simplex_filling_boundary_with_coherentHomotopy (C := C)
    (topologicalCoherentRealizationUnit_isCategoricalEquivalence C) b t.val t.prop
  let j : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} := SSet.yonedaEquiv.symm coherentIso.hom.edge
  refine ⟨s, hs, t, ht, ((Δ[2] : SSet.{u}) ◁ j) ≫ H, ?_, ?_, ?_⟩
  · rw [← Category.assoc]
    exact h₀
  · rw [← Category.assoc]
    exact h₁
  · rw [← whisker_exchange_assoc, hbd, whiskerLeft_fst_assoc]


open CartesianMonoidalCategory in
private theorem prism_comp_face_fst (k : Fin 3) (i : Fin 4) (a : (Δ[2] : SSet.{u}) ⟶ Δ[2])
    (h : ∀ j : Fin 3, (prismWalk k (i.succAbove j)).1 = (SSet.yonedaEquiv a) j) :
    stdSimplex.δ i ≫ prismSimplex k ≫ fst _ Δ[1] = a := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro j
  exact h j

private theorem prism_face_eq (k k' : Fin 3) (i i' : Fin 4)
    (h : ∀ j : Fin 3, prismWalk k (i.succAbove j) = prismWalk k' (i'.succAbove j)) :
    stdSimplex.δ i ≫ prismSimplex.{u} k = stdSimplex.δ i' ≫ prismSimplex k' := by
  apply SSet.yonedaEquiv.injective
  exact prodStdSimplex.objEquiv.injective (OrderHom.ext _ _ (funext h))

private theorem trianglePrism_first : stdSimplex.δ (3 : Fin 4) ≫ prismSimplex.{u} (2 : Fin 3) =
    (SSet.ι₀ : (Δ[2] : SSet.{u}) ⟶ Δ[2] ⊗ Δ[1]) := by
  apply SSet.yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply OrderHom.ext
  funext i
  fin_cases i <;> rfl

private theorem trianglePrism_last : stdSimplex.δ (0 : Fin 4) ≫ prismSimplex.{u} (0 : Fin 3) =
    (SSet.ι₁ : (Δ[2] : SSet.{u}) ⟶ Δ[2] ⊗ Δ[1]) := by
  apply SSet.yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply OrderHom.ext
  funext i
  fin_cases i <;> rfl

open CartesianMonoidalCategory in
private theorem trianglePrism_side (k : Fin 3) (i : Fin 4)
    (hi : i ≠ k.castSucc) (hi' : i ≠ k.succ) :
    ∃ (j : Fin 3) (l : Fin 2), stdSimplex.δ i ≫ prismSimplex.{u} k ≫ fst _ Δ[1] =
      stdSimplex.σ l ≫ stdSimplex.δ j := by
  fin_cases k <;> fin_cases i
  · exact (hi rfl).elim
  · exact (hi' rfl).elim
  · exact ⟨1, 0, prism_comp_face_fst _ _ _ fun k ↦ by fin_cases k <;> rfl⟩
  · exact ⟨2, 0, prism_comp_face_fst _ _ _ fun k ↦ by fin_cases k <;> rfl⟩
  · exact ⟨0, 0, prism_comp_face_fst _ _ _ fun k ↦ by fin_cases k <;> rfl⟩
  · exact (hi rfl).elim
  · exact (hi' rfl).elim
  · exact ⟨2, 1, prism_comp_face_fst _ _ _ fun k ↦ by fin_cases k <;> rfl⟩
  · exact ⟨0, 1, prism_comp_face_fst _ _ _ fun k ↦ by fin_cases k <;> rfl⟩
  · exact ⟨1, 1, prism_comp_face_fst _ _ _ fun k ↦ by fin_cases k <;> rfl⟩
  · exact (hi rfl).elim
  · exact (hi' rfl).elim

private theorem trianglePrism_degenerate_face {Q : SSet.{u}}
    (b : (∂Δ[2] : SSet.{u}) ⟶ Q) (H : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ Q)
    (hH : ((boundary 2).ι ▷ (Δ[1] : SSet.{u})) ≫ H = fst _ _ ≫ b)
    (k : Fin 3) (i : Fin 4) (j : Fin 3) (l : Fin 2)
    (h : stdSimplex.δ i ≫ prismSimplex.{u} k ≫ fst _ Δ[1] =
      stdSimplex.σ l ≫ stdSimplex.δ j) :
    stdSimplex.δ i ≫ prismSimplex k ≫ H = stdSimplex.σ l ≫ boundary.ι j ≫ b := by
  let a := stdSimplex.δ i ≫ prismSimplex k
  let s := lift (stdSimplex.σ l ≫ boundary.ι j) (a ≫ snd _ (Δ[1] : SSet.{u}))
  have ha : s ≫ ((boundary 2).ι ▷ (Δ[1] : SSet.{u})) = a := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, Category.assoc, boundary.ι_ι]
      exact ((Category.assoc _ _ _).trans h).symm
    · simp [s]
  rw [← Category.assoc, show stdSimplex.δ i ≫ prismSimplex k = a from rfl, ← ha,
    Category.assoc, hH, lift_fst_assoc, Category.assoc]

open CartesianMonoidalCategory in
/-- A prism constant on the triangle boundary gives three tetrahedra joining
its initial and final triangles. Their two other faces are degeneracies of the
prescribed boundary edges. -/
theorem trianglePrism_tetrahedra {Q : SSet.{u}} (b : (∂Δ[2] : SSet.{u}) ⟶ Q)
    (H : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ Q)
    (hH : ((boundary 2).ι ▷ (Δ[1] : SSet.{u})) ≫ H = fst _ _ ≫ b) :
    let T (k : Fin 3) := prismSimplex k ≫ H
    stdSimplex.δ (3 : Fin 4) ≫ T 2 = SSet.ι₀ ≫ H ∧
    stdSimplex.δ (2 : Fin 4) ≫ T 2 = stdSimplex.δ (2 : Fin 4) ≫ T 1 ∧
    stdSimplex.δ (1 : Fin 4) ≫ T 1 = stdSimplex.δ (1 : Fin 4) ≫ T 0 ∧
    stdSimplex.δ (0 : Fin 4) ≫ T 0 = SSet.ι₁ ≫ H ∧
    ∀ (k : Fin 3) (i : Fin 4), i ≠ k.castSucc → i ≠ k.succ →
      ∃ (j : Fin 3) (l : Fin 2),
        stdSimplex.δ i ≫ T k = stdSimplex.σ l ≫ boundary.ι j ≫ b := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, trianglePrism_first]
  · have h := prism_face_eq.{u} 2 1 2 2 (fun j ↦ by fin_cases j <;> rfl)
    rw [← Category.assoc, h, Category.assoc]
  · have h := prism_face_eq.{u} 1 0 1 1 (fun j ↦ by fin_cases j <;> rfl)
    rw [← Category.assoc, h, Category.assoc]
  · rw [← Category.assoc, trianglePrism_last]
  · intro k i hi hi'
    obtain ⟨j, l, h⟩ := trianglePrism_side.{u} k i hi hi'
    exact ⟨j, l, trianglePrism_degenerate_face b H hH k i j l h⟩

end Triangle

section Tetrahedron

open CoherentBoundary RealizedCoherentBoundary CoherentNerveBoundaryFillers

private abbrev tetraFace (i : Fin 4) :
    cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ coherentRealization.obj (∂Δ[3] : SSet.{u}) :=
  coherentRealizationStdSimplexIso.inv.app ⦋2⦌ ≫ coherentRealization.map (boundary.ι i)

private theorem tetraFace_obj (i : Fin 4) (j : Fin 3) :
    (tetraFace.{u} i).obj (node j) = boundaryVertex 2 (i.succAbove j) := by
  apply coherentBoundaryToThickening_objects_injective 2
  rw [boundaryVertex_label]
  exact congrArg (fun F : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶
    cosimplicialThickening.obj ⦋3⦌ ↦ F.obj (node j)) (face_to_boundary_to_thickening i)

private def chartHom {m : ℕ} (i j : Fin (m + 2)) :
    (boundaryVertex.{u} m i ⟶[SSet.{u}] boundaryVertex m j) ⟶
      nerve (Path (node i) (node j)) :=
  (coherentBoundaryToThickening m).map _ _ ≫
    eqToHom (congrArg₂ (fun x y : cosimplicialThickening.{u}.obj ⦋m + 1⦌ ↦
      x ⟶[SSet.{u}] y) (boundaryVertex_label m i) (boundaryVertex_label m j))

private def faceHom (i : Fin 4) (j k : Fin 3) :
    nerve (Path (node.{u} j) (node k)) ⟶
      (boundaryVertex.{u} 2 (i.succAbove j) ⟶[SSet.{u}] boundaryVertex 2 (i.succAbove k)) :=
  (tetraFace i).map (node j) (node k) ≫
    eqToHom (congrArg₂ (fun x y : coherentRealization.obj (∂Δ[3] : SSet.{u}) ↦
      x ⟶[SSet.{u}] y) (tetraFace_obj i j) (tetraFace_obj i k))

private theorem map_obj_cast {A B : SmallSimplicialCategory.{u}} (F : A ⟶ B)
    {x y x' y' : A} (hx : x = x') (hy : y = y') :
    eqToHom (congrArg₂ (fun a b : A ↦ a ⟶[SSet.{u}] b) hx hy) ≫ F.map x' y' =
      F.map x y ≫ eqToHom (congrArg₂ (fun a b : A ↦ F.obj a ⟶[SSet.{u}] F.obj b) hx hy) := by
  subst x' y'
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem faceHom_chart (i : Fin 4) (j k : Fin 3) :
    faceHom.{u} i j k ≫ chartHom  (i.succAbove j) (i.succAbove k) =
      nerveMap (SimplicialThickening.functorMap (SimplexCategory.δ i).toOrderHom.uliftMap
        (node.{u} j) (node k)) := by
  unfold faceHom chartHom
  rw [Category.assoc, ← Category.assoc (eqToHom _) ((coherentBoundaryToThickening 2).map _ _),
    map_obj_cast _ (tetraFace_obj i j) (tetraFace_obj i k)]
  simp only [Category.assoc, eqToHom_trans]
  rw [← Category.assoc]
  exact RealizedCoherentBoundary.map_eq_of_eq (face_to_boundary_to_thickening i) (node j) (node k)

private theorem chartHom_comp {m : ℕ} {i j k : Fin (m + 2)} {A : SSet.{u}}
    (f : A ⟶ (boundaryVertex.{u} m i ⟶[SSet.{u}] boundaryVertex m j))
    (g : A ⟶ (boundaryVertex.{u} m j ⟶[SSet.{u}] boundaryVertex m k)) :
    lift f g ≫ eComp SSet.{u} _ _ _ ≫ chartHom i k =
      lift (f ≫ chartHom i j) (g ≫ chartHom j k) ≫
        eComp SSet.{u} (node i) (node j) (node k) := by
  have h {x y z x' y' z' : cosimplicialThickening.{u}.obj ⦋m + 1⦌}
      (hx : x = x') (hy : y = y') (hz : z = z')
      (f' : A ⟶ (x ⟶[SSet.{u}] y)) (g' : A ⟶ (y ⟶[SSet.{u}] z)) :
      (lift f' g' ≫ eComp SSet.{u} x y z) ≫
        eqToHom (congrArg₂ (fun x y : cosimplicialThickening.{u}.obj ⦋m + 1⦌ ↦ x ⟶[SSet.{u}] y) hx hz) =
      lift (f' ≫ eqToHom (congrArg₂ (fun x y : cosimplicialThickening.{u}.obj ⦋m + 1⦌ ↦ x ⟶[SSet.{u}] y) hx hy))
        (g' ≫ eqToHom (congrArg₂ (fun x y : cosimplicialThickening.{u}.obj ⦋m + 1⦌ ↦ x ⟶[SSet.{u}] y) hy hz)) ≫
        eComp SSet.{u} x' y' z' := by
    subst x' y' z'
    simp
  unfold chartHom
  rw [← Category.assoc (eComp _ _ _ _) _ _, (coherentBoundaryToThickening m).map_comp,
    ← Category.assoc, ← Category.assoc, lift_map]
  rw [← Category.assoc]
  simpa only [Category.assoc] using! h (boundaryVertex_label m i) (boundaryVertex_label m j) (boundaryVertex_label m k) _ _

private theorem chartHom_endpoint (m : ℕ) :
    chartHom.{u} (m := m) 0 (Fin.last (m + 1)) ≫ (endpointCubeIso m).hom =
      (boundaryHomIso m).hom ≫ (simplicialCubeBoundary m).ι := by
  rw [boundaryHomIso_ι]
  simp only [chartHom, simplexHomIso, Iso.trans_hom, asIso_hom]
  rfl

private def squareCoordinates : ULift.{u} (Fin 2 × Fin 2) ≃o Set (ULift.{u} (Fin 2)) := by
  classical
  refine
    { toFun := fun p ↦ {i | (if i.down = 0 then p.down.1 else p.down.2) = 1}
      invFun := fun S ↦ ULift.up (if ULift.up 0 ∈ S then 1 else 0, if ULift.up 1 ∈ S then 1 else 0)
      left_inv := ?_
      right_inv := ?_
      map_rel_iff' := ?_ }
  · rintro ⟨a,b⟩
    apply ULift.ext
    simp only [Set.mem_ofPred_eq]
    fin_cases a <;> fin_cases b <;> simp
  · intro S
    ext ⟨i⟩
    fin_cases i
    · change (if ULift.up 0 ∈ S then (1 : Fin 2) else 0) = 1 ↔ ULift.up 0 ∈ S
      split <;> simp_all
    · change (if ULift.up 1 ∈ S then (1 : Fin 2) else 0) = 1 ↔ ULift.up 1 ∈ S
      split <;> simp_all
  · rintro ⟨a,b⟩ ⟨c,d⟩
    change (∀ i : ULift.{u} (Fin 2), (if i.down = 0 then a else b) = 1 →
      (if i.down = 0 then c else d) = 1) ↔ (a ≤ c ∧ b ≤ d)
    have h (x y : Fin 2) : (x = 1 → y = 1) ↔ x ≤ y := by
      fin_cases x <;> fin_cases y <;> decide
    rw [← h a c, ← h b d]
    constructor
    · exact fun hs ↦ ⟨hs (ULift.up 0), hs (ULift.up 1)⟩
    · rintro ⟨ha, hb⟩ ⟨i⟩
      fin_cases i
      · exact ha
      · exact hb

private def squareCubeIso : (Δ[1] : SSet.{u}) ⊗ Δ[1] ≅ simplicialCube 2 :=
  prodStdSimplex.isoNerve 1 1 ≪≫ nerveFunctor.mapIso
    (Cat.isoOfEquiv (C := Cat.of (ULift.{u} (Fin 2 × Fin 2)))
      (D := Cat.of (Set (ULift.{u} (Fin 2)))) squareCoordinates.equivalence
      squareCoordinates.symm_apply_apply squareCoordinates.apply_symm_apply
      (fun p ↦ by
        change (_ : p ⟶ squareCoordinates.symm (squareCoordinates p)) = _
        exact ULift.ext (Subsingleton.elim _ _))
      (fun p ↦ by
        change (_ : squareCoordinates (squareCoordinates.symm p) ⟶ p) = _
        exact Subsingleton.elim _ _))

private def squareSide (i j : Fin 2) : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  if i = 0 then leftCylinderEndpoint j Δ[1] else
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j))

private theorem squareSide_app (i j : Fin 2) {q : SimplexCategoryᵒᵖ}
    (z : (Δ[1] : SSet.{u}).obj q) :
    (squareSide i j).app q z =
      if i = 0 then (SSet.const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm j) |>.app q z, z)
      else (z, SSet.const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm j) |>.app q z) := by
  fin_cases i <;> rfl

private theorem squareCubeIso_mem {n : ℕ} (z : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋n⦌)
    (i : Fin 2) (k : Fin (n + 1)) :
    ULift.up i ∈ (squareCubeIso.hom.app _ z).obj k ↔
      (if i = 0 then z.1 k else z.2 k) = 1 := Iff.rfl

private theorem range_squareSide_le (i j : Fin 2) :
    Subcomplex.range (squareSide i j ≫ squareCubeIso.{u}.hom) ≤ simplicialCubeBoundary 2 := by
  rintro ⟨⟨n⟩⟩ _ ⟨z, rfl⟩
  have h (k : Fin (n + 1)) :
      ULift.up i ∈ (squareCubeIso.hom.app _ ((squareSide i j).app _ z)).obj k ↔ j = 1 := by
    rw [squareCubeIso_mem, squareSide_app]
    fin_cases i <;> rfl
  fin_cases j
  · apply (le_sup_of_le_right (le_iSup simplicialCubeLowerFace i)) (i := op ⦋n⦌)
    exact fun hm ↦ by simpa using (h (Fin.last n)).mp hm
  · apply (le_sup_of_le_left (le_iSup simplicialCubeUpperFace i)) (i := op ⦋n⦌)
    exact (h 0).mpr rfl

/-- A side of the endpoint square, with coordinate `i` fixed at `j`. -/
@[no_expose] def endpointSquareSide (i j : Fin 2) : (Δ[1] : SSet.{u}) ⟶ (simplicialCubeBoundary 2 : SSet.{u}) :=
  Subcomplex.lift (squareSide i j ≫ squareCubeIso.hom) (range_squareSide_le i j)

private theorem endpointSquareSide_ι (i j : Fin 2) :
    endpointSquareSide.{u} i j ≫ (simplicialCubeBoundary 2).ι =
      squareSide i j ≫ squareCubeIso.hom :=
  Subcomplex.lift_ι _ _

private theorem squareSide_cover {q : SimplexCategoryᵒᵖ}
    (z : (simplicialCubeBoundary.{u} 2 : SSet).obj q) :
    ∃ (i j : Fin 2) (x : (Δ[1] : SSet.{u}).obj q), (endpointSquareSide i j).app q x = z := by
  obtain ⟨⟨n⟩⟩ := q
  let w := squareCubeIso.inv.app (op ⦋n⦌) z.val
  have hw : squareCubeIso.hom.app (op ⦋n⦌) w = z.val :=
    ConcreteCategory.congr_hom (NatTrans.congr_app squareCubeIso.inv_hom_id _) _
  have hz := z.prop
  simp only [simplicialCubeBoundary, Subfunctor.max_obj, Subfunctor.iSup_obj, Set.mem_union,
    Set.mem_iUnion] at hz
  have H (i j : Fin 2) (h : ∀ k, (if i = 0 then w.1 k else w.2 k) = j) :
      ∃ x : (Δ[1] : SSet.{u}) _⦋n⦌, (endpointSquareSide i j).app _ x = z := by
    refine ⟨if i = 0 then w.2 else w.1, Subtype.ext ?_⟩
    change squareCubeIso.hom.app _ ((squareSide i j).app _ _) = z.val
    rw [← hw, squareSide_app]
    congr 1
    fin_cases i
    · exact Prod.ext (stdSimplex.ext _ _ fun k ↦ (h k).symm) rfl
    · exact Prod.ext rfl (stdSimplex.ext _ _ fun k ↦ (h k).symm)
  rcases hz with ⟨i, hi⟩ | ⟨i, hi⟩
  · refine ⟨i, 1, H i 1 fun k ↦ ?_⟩
    apply (squareCubeIso_mem w i k).mp
    rw [hw]
    exact leOfHom (z.val.map (homOfLE (Fin.zero_le k))) hi
  · refine ⟨i, 0, H i 0 fun k ↦ ?_⟩
    have hne : (if i = 0 then w.1 k else w.2 k) ≠ 1 := by
      intro he
      have hm := (squareCubeIso_mem w i k).mpr he
      rw [hw] at hm
      exact hi (leOfHom (z.val.map (homOfLE (Fin.le_last k))) hm)
    generalize he : (if i = 0 then w.1 k else w.2 k) = b at *
    fin_cases b
    · rfl
    · exact (hne rfl).elim

private theorem hom_ext_of_cover {I : Type} {A X M : SSet.{u}}
    (side : I → (A ⟶ X))
    (cover : ∀ (q : SimplexCategoryᵒᵖ) (z : X.obj q), ∃ i x, (side i).app q x = z)
    {f g : X ⟶ M} (h : ∀ i, side i ≫ f = side i ≫ g) : f = g := by
  refine NatTrans.ext (funext fun q ↦ ?_)
  apply ConcreteCategory.hom_ext
  intro z
  obtain ⟨i, x, hx⟩ := cover q z
  have h' : f.app q ((side i).app q x) = g.app q ((side i).app q x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (h i) q) x
  exact (congrArg (f.app q) hx.symm).trans (h'.trans (congrArg (g.app q) hx))

private theorem endpointSquareSide_hom_ext {M : SSet.{u}}
    {f g : (simplicialCubeBoundary 2 : SSet.{u}) ⟶ M}
    (h : ∀ i j, endpointSquareSide i j ≫ f = endpointSquareSide i j ≫ g) : f = g :=
  hom_ext_of_cover (fun p : Fin 2 × Fin 2 ↦ endpointSquareSide p.1 p.2)
    (fun _ z ↦ by
      obtain ⟨i, j, x, hx⟩ := squareSide_cover z
      exact ⟨(i, j), x, hx⟩)
    (fun p ↦ h p.1 p.2)

open LeanFormalizations.Quasicategories.SimplicialSquareGluing in
private theorem square_commutes {M : SSet.{u}}
    {a b c d : M _⦋0⦌} (f : Edge a b) (g : Edge b d) (h : Edge a c) (k : Edge c d)
    (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ M)
    (hf : SSet.ι₀ ≫ s = SSet.yonedaEquiv.symm f.edge)
    (hg : leftCylinderEndpoint 1 Δ[1] ≫ s = SSet.yonedaEquiv.symm g.edge)
    (hh : leftCylinderEndpoint 0 Δ[1] ≫ s = SSet.yonedaEquiv.symm h.edge)
    (hk : SSet.ι₁ ≫ s = SSet.yonedaEquiv.symm k.edge) :
    FundamentalGroupoid.homMk f ≫ FundamentalGroupoid.homMk g =
      FundamentalGroupoid.homMk h ≫ FundamentalGroupoid.homMk k := by
  let t := SSet.yonedaEquiv (triangle10 ≫ s)
  let t' := SSet.yonedaEquiv (triangle01 ≫ s)
  have δ10₂ : stdSimplex.δ 2 ≫ triangle10.{u} = SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [triangle10, Category.assoc, lift_fst, lift_snd, ι₀_fst, ι₀_snd] <;> decide
  have δ10₀ : stdSimplex.δ 0 ≫ triangle10.{u} = leftCylinderEndpoint 1 Δ[1] := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [triangle10, leftCylinderEndpoint, Category.assoc, lift_fst, lift_snd] <;> decide
  have δ01₂ : stdSimplex.δ 2 ≫ triangle01.{u} = leftCylinderEndpoint 0 Δ[1] := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [triangle01, leftCylinderEndpoint, Category.assoc, lift_fst, lift_snd] <;> decide
  have δ01₀ : stdSimplex.δ 0 ≫ triangle01.{u} = SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [triangle01, Category.assoc, lift_fst, lift_snd, ι₁_fst, ι₁_snd] <;> decide
  have face {i : Fin 3} {v : (Δ[2] : SSet.{u}) ⟶ M} {e : M _⦋1⦌}
      (he : stdSimplex.δ i ≫ v = SSet.yonedaEquiv.symm e) :
      M.δ i (SSet.yonedaEquiv v) = e := by
    apply SSet.yonedaEquiv.symm.injective
    rwa [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
  have h₂ : M.δ 2 t = f.edge := face (by rw [← Category.assoc, δ10₂, hf])
  have h₀ : M.δ 0 t = g.edge := face (by rw [← Category.assoc, δ10₀, hg])
  let e : Edge a d := Edge.mk (M.δ 1 t)
    (by rw [show M.δ 1 (M.δ 1 t) = M.δ 1 (M.δ 2 t) from by
              exact (SSet.δ_comp_δ_apply (by decide : (1 : Fin 2) ≤ (1 : Fin 2)) t).symm,
            h₂, f.src_eq])
    (by rw [show M.δ 0 (M.δ 1 t) = M.δ 0 (M.δ 0 t) from by
              exact SSet.δ_comp_δ_apply (by decide : (0 : Fin 2) ≤ (0 : Fin 2)) t,
            h₀, g.tgt_eq])
  have h₁' : M.δ 1 t' = e.edge := by
    apply SSet.yonedaEquiv.symm.injective
    dsimp [t, t', e]
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← stdSimplex.δ_comp_yonedaEquiv_symm,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← Category.assoc, ← Category.assoc,
      δ₁_triangle10, δ₁_triangle01]
  exact (Edge.CompStruct.mk (e₀₁ := f) (e₁₂ := g) (e₀₂ := e) t h₂ h₀ rfl).homMk_comp.trans
    (Edge.CompStruct.mk (e₀₁ := h) (e₁₂ := k) (e₀₂ := e) t'
      (face (by rw [← Category.assoc, δ01₂, hh]))
      (face (by rw [← Category.assoc, δ01₀, hk])) h₁').homMk_comp.symm

private def trianglePath : (Δ[1] : SSet.{u}) ⟶ nerve (Path (node (0 : Fin 3)) (node 2)) :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁
    (fromEndpoint (by decide) (spine (0 : Fin 3) 1 2 (by decide) (by decide))))

private def edgePath {n : ℕ} (i j : Fin (n + 1)) (h : i ≤ j) :
    (Δ[1] : SSet.{u}) ⟶ nerve (Path (node.{u} i) (node j)) :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (𝟙 (endpoint i j h)))

private abbrev tetraHom (i j : Fin 4) :=
  boundaryVertex.{u} 2 i ⟶[SSet.{u}] boundaryVertex 2 j

private def boundaryComp {i j k : Fin 4} (f : (Δ[1] : SSet.{u}) ⟶ tetraHom i j)
    (g : (Δ[1] : SSet.{u}) ⟶ tetraHom j k) : (Δ[1] : SSet.{u}) ⟶ tetraHom i k :=
  lift f g ≫ eComp SSet.{u} (boundaryVertex 2 i) (boundaryVertex 2 j) (boundaryVertex 2 k)

private def actualTetraSide (i j : Fin 2) : (Δ[1] : SSet.{u}) ⟶ tetraHom 0 3 :=
  if i = 0 then
    if j = 0 then trianglePath ≫ faceHom 1 0 2
    else boundaryComp (i := 0) (j := 1) (k := 3)
      (edgePath 0 1 (by decide) ≫ faceHom 3 0 1) (trianglePath ≫ faceHom 0 0 2)
  else
    if j = 0 then trianglePath ≫ faceHom 2 0 2
    else boundaryComp (i := 0) (j := 2) (k := 3)
      (trianglePath ≫ faceHom 3 0 2) (edgePath 1 2 (by decide) ≫ faceHom 0 1 2)

private abbrev facePath (i : Fin 4) (j k : Fin 3)
    (f : (Δ[1] : SSet.{u}) ⟶ nerve (Path (node j) (node k))) :=
  f ≫ nerveMap (SimplicialThickening.functorMap (SimplexCategory.δ i).toOrderHom.uliftMap
    (node.{u} j) (node k))

private theorem facePath_eq (i : Fin 4) (j k : Fin 3)
    (f : (Δ[1] : SSet.{u}) ⟶ nerve (Path (node j) (node k))) :
    (f ≫ faceHom i j k) ≫ chartHom (i.succAbove j) (i.succAbove k) = facePath i j k f := by
  rw [Category.assoc, faceHom_chart]
  rfl

private def chartTetraSide (i j : Fin 2) : (Δ[1] : SSet.{u}) ⟶
    nerve (Path (node (0 : Fin 4)) (node 3)) :=
  if i = 0 then
    if j = 0 then facePath 1 0 2 trianglePath
    else lift (facePath 3 0 1 (edgePath 0 1 (by decide))) (facePath 0 0 2 trianglePath) ≫
      eComp SSet.{u} (node (0 : Fin 4)) (node 1) (node 3)
  else
    if j = 0 then facePath 2 0 2 trianglePath
    else lift (facePath 3 0 2 trianglePath) (facePath 0 1 2 (edgePath 1 2 (by decide))) ≫
      eComp SSet.{u} (node (0 : Fin 4)) (node 2) (node 3)

private theorem actualTetraSide_chartHom (i j : Fin 2) :
    actualTetraSide.{u} i j ≫ chartHom 0 3 = chartTetraSide i j := by
  fin_cases i <;> fin_cases j
  · exact facePath_eq 1 0 2 trianglePath
  · change boundaryComp _ _ ≫ _ = _
    rw [boundaryComp, Category.assoc, chartHom_comp]
    exact congrArg₂ (fun p q ↦ lift p q ≫ eComp SSet.{u} (node (0 : Fin 4)) (node 1) (node 3))
      (facePath_eq 3 0 1 (edgePath 0 1 (by decide))) (facePath_eq 0 0 2 trianglePath)
  · exact facePath_eq 2 0 2 trianglePath
  · change boundaryComp _ _ ≫ _ = _
    rw [boundaryComp, Category.assoc, chartHom_comp]
    exact congrArg₂ (fun p q ↦ lift p q ≫ eComp SSet.{u} (node (0 : Fin 4)) (node 2) (node 3))
      (facePath_eq 3 0 2 trianglePath) (facePath_eq 0 1 2 (edgePath 1 2 (by decide)))

private theorem yoneda_comp_obj {n : ℕ} {i j k : Fin (n + 1)}
    (f : (Δ[1] : SSet.{u}) ⟶ nerve (Path (node i) (node j)))
    (g : (Δ[1] : SSet.{u}) ⟶ nerve (Path (node j) (node k))) (t : Fin 2) :
    (SSet.yonedaEquiv (lift f g ≫ eComp SSet.{u} (node i) (node j) (node k))).obj t =
      (SSet.yonedaEquiv f).obj t ≫ (SSet.yonedaEquiv g).obj t := rfl

private theorem facePath_set (i : Fin 4) (j k : Fin 3)
    (f : (Δ[1] : SSet.{u}) ⟶ nerve (Path (node j) (node k))) (t : Fin 2) :
    ((SSet.yonedaEquiv (facePath i j k f)).obj t).I =
      (SimplexCategory.δ i).toOrderHom.uliftMap '' ((SSet.yonedaEquiv f).obj t).I := rfl

private theorem trianglePath_set (t : Fin 2) :
    ((SSet.yonedaEquiv trianglePath.{u}).obj t).I =
      if t = 0 then {ULift.up 0, ULift.up 2} else {ULift.up 0, ULift.up 1, ULift.up 2} := by
  unfold trianglePath
  erw [Equiv.apply_symm_apply]
  fin_cases t
  · rfl
  · change (({ULift.up 0, ULift.up 1} : Set (ULift.{u} (Fin 3))) ∪
      {ULift.up 1, ULift.up 2}) = {ULift.up 0, ULift.up 1, ULift.up 2}
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

private theorem edgePath_set {n : ℕ} (i j : Fin (n + 1)) (h : i ≤ j) (t : Fin 2) :
    ((SSet.yonedaEquiv (edgePath.{u} i j h)).obj t).I = {ULift.up i, ULift.up j} := by
  unfold edgePath
  erw [Equiv.apply_symm_apply]
  fin_cases t <;> rfl

set_option maxHeartbeats 600000 in
private theorem actualTetraSide_chart (i j : Fin 2) :
    actualTetraSide.{u} i j ≫ chartHom 0 3 ≫ (endpointCubeIso 2).hom =
      squareSide i j ≫ squareCubeIso.hom := by
  rw [← Category.assoc, actualTetraSide_chartHom]
  apply SSet.yonedaEquiv.injective
  apply nerve.ext_of_isThin
  funext t
  ext ⟨k⟩
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, endpointCubeIso_app_mem, squareCubeIso_mem]
  have hs : SSet.yonedaEquiv (squareSide.{u} i j) =
      (squareSide i j).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) := rfl
  rw [hs, squareSide_app]
  have comp_set {n : ℕ} {a b c : Thick.{u} n} (p : Path a b) (q : Path b c) :
      (p ≫ q).I = p.I ∪ q.I := rfl
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases t
  all_goals
    simp [chartTetraSide, CoherentBoundary.interiorVertex]
    try erw [yoneda_comp_obj, comp_set]
    repeat' erw [facePath_set]
    repeat' erw [trianglePath_set]
    try erw [edgePath_set]
    simp only [ite_true, ite_false, show (1 : Fin 2) ≠ 0 by decide,
      Set.image_insert_eq, Set.image_singleton, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    decide

private theorem actualTetraSide_boundaryHomIso (i j : Fin 2) :
    actualTetraSide.{u} i j ≫ (boundaryHomIso 2).hom = endpointSquareSide i j := by
  apply (cancel_mono (simplicialCubeBoundary 2).ι).mp
  rw [Category.assoc, ← chartHom_endpoint, endpointSquareSide_ι]
  exact actualTetraSide_chart i j

set_option backward.isDefEq.respectTransparency false in
private theorem tetraFace_action {D : SmallSimplicialCategory.{u}}
    (b : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 4) :
    tetraFace i ≫ boundaryAdjunct b = SSet.yonedaEquiv (boundary.ι i ≫ b) := by
  let G := boundaryAdjunct b
  let F := SSet.yonedaEquiv (boundary.ι i ≫ b)
  let e := coherentRealizationStdSimplexIso.{u}.app ⦋2⦌
  apply (cancel_epi e.hom).mp
  have he : coherentRealizationAdjunction.homEquiv _ _ e.hom = SSet.yonedaEquiv.symm
      (𝟙 (cosimplicialThickening.{u}.obj ⦋2⦌)) := ordinal_adjunct 1
  change e.hom ≫ (e.inv ≫ coherentRealization.map (boundary.ι i)) ≫ G = e.hom ≫ F
  rw [← Category.assoc e.hom, Iso.hom_inv_id_assoc]
  apply (coherentRealizationAdjunction.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply,
    Adjunction.homEquiv_naturality_right, he]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact (Category.id_comp F).symm

/-- The long Hom path used for a 2-simplex of a coherent nerve. It travels
from the direct edge to the enriched composite of the other two edges. -/
@[no_expose] def coherentNerveTrianglePath {D : SmallSimplicialCategory.{u}}
    (t : (Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) :
    (Δ[1] : SSet.{u}) ⟶
      ((SSet.yonedaEquiv t).obj ⟨ULift.up 0⟩ ⟶[SSet.{u}]
        (SSet.yonedaEquiv t).obj ⟨ULift.up 2⟩) :=
  trianglePath ≫ (SSet.yonedaEquiv t).map (node 0) (node 2)

set_option backward.isDefEq.respectTransparency false in
/-- A degenerate triangular face contributes a constant long-Hom path. -/
theorem coherentNerveTrianglePath_degenerate {D : SmallSimplicialCategory.{u}}
    (t : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 2) :
    ∃ a, coherentNerveTrianglePath (stdSimplex.σ i ≫ t) = SSet.const a := by
  let F : cosimplicialThickening.{u}.obj ⦋1⦌ ⟶ D := SSet.yonedaEquiv t
  let G := cosimplicialThickening.{u}.map (SimplexCategory.σ i)
  have h : (SSet.yonedaEquiv (stdSimplex.σ i ≫ t) :
      cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ D) = G ≫ F :=
    (SSet.yonedaEquiv_naturality (SimplexCategory.σ i) t).symm
  unfold coherentNerveTrianglePath
  rw [h]
  let p := trianglePath ≫ G.map (node 0) (node 2)
  let a := p.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  have : Subsingleton (Path (G.obj (node 0)) (G.obj (node 2))) :=
    SimplicialThickening.Path.subsingleton_of_forall_not_lt fun ⟨k⟩ hk h' ↦
      (show ∀ x y z : Fin 2, x < y → ¬ y < z by decide) _ k _ hk h'
  have hp : p = SSet.const a := SimplicialThickening.hom_ext_of_subsingleton _ _
  refine ⟨(F.map _ _).app (op ⦋0⦌) a, ?_⟩
  change p ≫ F.map _ _ = _
  rw [hp, SSet.const_comp]

private theorem trianglePath_cube : trianglePath.{u} ≫ (endpointCubeIso 1).hom =
    simplicialIntervalCubeIso.hom := by
  apply SSet.yonedaEquiv.injective
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  ext j
  obtain rfl : j = ULift.up (0 : Fin 1) := Subsingleton.elim ..
  rw [SSet.yonedaEquiv_comp, endpointCubeIso_app_mem, trianglePath_set]
  change _ ↔ ULift.up (0 : Fin 1) ∈ (simplicialIntervalCubeIso.hom.app _
    (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).obj i
  rw [simplicialIntervalCubeIso_app_mem]
  have hi : (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) i = i := rfl
  rw [hi]
  fin_cases i <;> simp [interiorVertex]

set_option backward.isDefEq.respectTransparency false in
/-- The interval used to extract the class of a boundary filler is the long
Hom path of its actual simplex, transported to the boundary's endpoint Hom. -/
theorem coherentNerveTriangleEdge_path {D : SmallSimplicialCategory.{u}}
    (b : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (t : NerveFillers b) :
    ∃ h : ((SSet.yonedaEquiv t.val).obj ⟨ULift.up 0⟩ ⟶[SSet.{u}]
        (SSet.yonedaEquiv t.val).obj ⟨ULift.up 2⟩) = endpointHom b,
      SSet.yonedaEquiv.symm (coherentNerveTriangleEdge b t).edge =
        coherentNerveTrianglePath t.val ≫ eqToHom h := by
  let e := coherentRealizationStdSimplexIso.{u}.app ⦋2⦌
  let F := (coherentRealizationAdjunction.homEquiv _ _).symm t.val
  let G := e.inv ≫ F
  have hModel := restrict_to_model (adjunct_restrict b t)
  have hAdj : e.hom ≫ G = F := e.hom_inv_id_assoc F
  have hYoneda : G = SSet.yonedaEquiv t.val := by
    apply (cancel_epi e.hom).1
    rw [hAdj]
    apply (coherentRealizationAdjunction.homEquiv _ _).injective
    rw [Equiv.apply_symm_apply, Adjunction.homEquiv_naturality_right, ordinal_adjunct 1]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (Category.id_comp (SSet.yonedaEquiv t.val : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ D)).symm
  have hNormalize : (⟨e.hom ≫ G, restrict_of_model hModel⟩ :
      RealizationFillers (boundaryAdjunct b)) = adjunctEquiv b t := Subtype.ext hAdj
  have hEndpoint := realizationEndpointMap_model b hModel
  rw [hNormalize] at hEndpoint
  change (endpointFiller b t).val = _ at hEndpoint
  have objEq (x : cosimplicialThickening.{u}.obj ⦋2⦌) :
      G.obj x = (SSet.yonedaEquiv t.val).obj x := congrArg (fun f ↦ f.obj x) hYoneda
  let k := congrArg₂ (fun x y : D ↦ x ⟶[SSet.{u}] y) (objEq (node 0)) (objEq (node 2))
  let l := congrArg (fun T : pathModel.{u} 1 ⟶ D ↦ T.obj ⟨⊥⟩ ⟶[SSet.{u}] T.obj ⟨⊤⟩) hModel
  refine ⟨k.symm.trans l, ?_⟩
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv
    (simplicialIntervalCubeIso.hom ≫ (endpointFiller b t).val)) = _
  rw [Equiv.symm_apply_apply, hEndpoint, ← trianglePath_cube, Category.assoc, Iso.hom_inv_id_assoc]
  have hm := RealizedCoherentBoundary.map_eq_of_eq hYoneda (node 0) (node 2)
  change G.map (node 0) (node 2) ≫ eqToHom k = _ at hm
  have hm' : G.map (node 0) (node 2) =
      (SSet.yonedaEquiv t.val).map (node 0) (node 2) ≫ eqToHom k.symm := by
    rw [← hm, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  change trianglePath ≫ G.map (node 0) (node 2) ≫ eqToHom l =
    (trianglePath ≫ (SSet.yonedaEquiv t.val).map (node 0) (node 2)) ≫ eqToHom (k.symm.trans l)
  simp only [hm', Category.assoc, eqToHom_trans]

private theorem faceHom_action {D : SmallSimplicialCategory.{u}}
    (b : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 4) (j k : Fin 3) :
    let F := SSet.yonedaEquiv (boundary.ι i ≫ b)
    let G := boundaryAdjunct b
    let h (l : Fin 3) : F.obj (node l) = G.obj (boundaryVertex 2 (i.succAbove l)) :=
      (congrArg (fun E : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ D ↦ E.obj (node l))
        (tetraFace_action b i)).symm.trans (congrArg G.obj (tetraFace_obj i l))
    faceHom i j k ≫ G.map _ _ =
      F.map (node j) (node k) ≫ eqToHom (congrArg₂ (fun x y : D ↦ x ⟶[SSet.{u}] y) (h j) (h k)) := by
  dsimp only [faceHom]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg ((tetraFace i).map _ _ ≫ ·)
    (map_obj_cast _ (tetraFace_obj i j) (tetraFace_obj i k))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  have hh := RealizedCoherentBoundary.map_eq_of_eq (tetraFace_action b i).symm (node j) (node k)
  exact (congrArg (· ≫ _) hh.symm).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _)))

private def realizedTetrahedronSide {D : SmallSimplicialCategory.{u}}
    (b : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i j : Fin 2) :
    (Δ[1] : SSet.{u}) ⟶ endpointHom b :=
  actualTetraSide i j ≫ (boundaryAdjunct b).map _ _

private theorem realizedTetrahedronSide_eq {D : SmallSimplicialCategory.{u}}
    (b : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i j : Fin 2) :
    realizedTetrahedronSide b i j = endpointSquareSide i j ≫ endpointBoundaryMap b := by
  rw [← actualTetraSide_boundaryHomIso, realizedTetrahedronSide, endpointBoundaryMap,
    Category.assoc, Iso.hom_inv_id_assoc]
  rfl

private abbrev tetraVertex {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (j : Fin 4) :=
  (boundaryAdjunct B).obj (boundaryVertex 2 j)

private theorem tetraFaceObjEq {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 4) (l : Fin 3) :
    (SSet.yonedaEquiv (boundary.ι i ≫ B)).obj (node l) = tetraVertex B (i.succAbove l) :=
  (congrArg (fun E : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ D ↦ E.obj (node l))
    (tetraFace_action B i)).symm.trans (congrArg (boundaryAdjunct B).obj (tetraFace_obj i l))

private def tetraFaceMap {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 4) (j k : Fin 3) :
    nerve (Path (node.{u} j) (node k)) ⟶
      (tetraVertex B (i.succAbove j) ⟶[SSet.{u}] tetraVertex B (i.succAbove k)) :=
  (SSet.yonedaEquiv (boundary.ι i ≫ B)).map (node j) (node k) ≫
    eqToHom (congrArg₂ (fun x y : D ↦ x ⟶[SSet.{u}] y) (tetraFaceObjEq B i j) (tetraFaceObjEq B i k))

private theorem faceHom_action' {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 4) (j k : Fin 3) :
    faceHom i j k ≫ (boundaryAdjunct B).map _ _ = tetraFaceMap B i j k :=
  faceHom_action B i j k

/-- The sides of the endpoint square, with coordinate `i` fixed at `j`.
The sides `(1, 0)` and `(0, 0)` come from faces 2 and 1. The side
`(0, 1)` is face 0 precomposed with edge 01, and the side `(1, 1)`
is face 3 postcomposed with edge 23. -/
@[no_expose] def coherentNerveTetrahedronSide {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i j : Fin 2) :
    (Δ[1] : SSet.{u}) ⟶ endpointHom B :=
  if i = 0 then
    if j = 0 then trianglePath ≫ tetraFaceMap B 1 0 2
    else lift (edgePath 0 1 (by decide) ≫ tetraFaceMap B 3 0 1)
        (trianglePath ≫ tetraFaceMap B 0 0 2) ≫
      eComp SSet.{u} (tetraVertex B 0) (tetraVertex B 1) (tetraVertex B 3)
  else
    if j = 0 then trianglePath ≫ tetraFaceMap B 2 0 2
    else lift (trianglePath ≫ tetraFaceMap B 3 0 2)
        (edgePath 1 2 (by decide) ≫ tetraFaceMap B 0 1 2) ≫
      eComp SSet.{u} (tetraVertex B 0) (tetraVertex B 2) (tetraVertex B 3)

set_option backward.isDefEq.respectTransparency false in
private theorem realizedTetrahedronSide_faces {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i j : Fin 2) :
    realizedTetrahedronSide B i j = coherentNerveTetrahedronSide B i j := by
  unfold realizedTetrahedronSide coherentNerveTetrahedronSide actualTetraSide
  split <;> split
  · exact Category.assoc _ _ _ |>.trans (congrArg (trianglePath ≫ ·) (faceHom_action' B 1 0 2))
  · simp only [boundaryComp, Category.assoc, (boundaryAdjunct B).map_comp, lift_map_assoc]
    exact congrArg₂ (fun p q ↦ lift p q ≫
        eComp SSet.{u} (tetraVertex B 0) (tetraVertex B 1) (tetraVertex B 3))
      (congrArg (edgePath 0 1 (by decide) ≫ ·) (faceHom_action' B 3 0 1))
      (congrArg (trianglePath ≫ ·) (faceHom_action' B 0 0 2))
  · exact Category.assoc _ _ _ |>.trans (congrArg (trianglePath ≫ ·) (faceHom_action' B 2 0 2))
  · simp only [boundaryComp, Category.assoc, (boundaryAdjunct B).map_comp, lift_map_assoc]
    exact congrArg₂ (fun p q ↦ lift p q ≫
        eComp SSet.{u} (tetraVertex B 0) (tetraVertex B 2) (tetraVertex B 3))
      (congrArg (trianglePath ≫ ·) (faceHom_action' B 3 0 2))
      (congrArg (edgePath 1 2 (by decide) ≫ ·) (faceHom_action' B 0 1 2))

/-- The sides calculated from the actual triangular faces are the four
restrictions of the endpoint cubical boundary. Coordinates 0 and 1
correspond to the interior vertices 1 and 2 of the tetrahedron. -/
theorem coherentNerveTetrahedronSide_eq {D : SmallSimplicialCategory.{u}}
    (b : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i j : Fin 2) :
    coherentNerveTetrahedronSide b i j = endpointSquareSide i j ≫ endpointBoundaryMap b :=
  (realizedTetrahedronSide_faces b i j).symm.trans (realizedTetrahedronSide_eq b i j)

private theorem cubeFiller_iff_square {D : SmallSimplicialCategory.{u}}
    (b : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) :
    Nonempty (CubeFillers b) ↔
      ∃ s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ endpointHom b,
        ∀ i j, squareSide i j ≫ s = coherentNerveTetrahedronSide b i j := by
  constructor
  · rintro ⟨⟨s, hs⟩⟩
    refine ⟨squareCubeIso.hom ≫ s, fun i j ↦ ?_⟩
    rw [← Category.assoc, ← endpointSquareSide_ι, Category.assoc, hs,
      coherentNerveTetrahedronSide_eq]
  · rintro ⟨s, hs⟩
    refine ⟨⟨squareCubeIso.inv ≫ s, ?_⟩⟩
    apply endpointSquareSide_hom_ext
    intro i j
    rw [← Category.assoc, endpointSquareSide_ι, Category.assoc, Iso.hom_inv_id_assoc,
      hs, coherentNerveTetrahedronSide_eq]

set_option backward.isDefEq.respectTransparency false in
private theorem cubeFiller_iff_commutes {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) [(endpointHom B).KanComplex]
    {a b c d : (endpointHom B) _⦋0⦌}
    (f : Edge a b) (g : Edge b d) (h : Edge a c) (k : Edge c d)
    (hf : coherentNerveTetrahedronSide B 1 0 = SSet.yonedaEquiv.symm f.edge)
    (hg : coherentNerveTetrahedronSide B 0 1 = SSet.yonedaEquiv.symm g.edge)
    (hh : coherentNerveTetrahedronSide B 0 0 = SSet.yonedaEquiv.symm h.edge)
    (hk : coherentNerveTetrahedronSide B 1 1 = SSet.yonedaEquiv.symm k.edge) :
    Nonempty (CubeFillers B) ↔
      FundamentalGroupoid.homMk f ≫ FundamentalGroupoid.homMk g =
        FundamentalGroupoid.homMk h ≫ FundamentalGroupoid.homMk k := by
  rw [cubeFiller_iff_square]
  constructor
  · rintro ⟨s, hs⟩
    exact square_commutes f g h k s ((hs 1 0).trans hf) ((hs 0 1).trans hg)
      ((hs 0 0).trans hh) ((hs 1 1).trans hk)
  · intro hs
    obtain ⟨s, hs₀, hs₁, hs₂, hs₃⟩ :=
      exists_mappingSpaceSquare_of_fundamentalGroupoid_commutes f g h k hs
    refine ⟨s, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · exact hs₂.trans hh.symm
    · exact hs₁.trans hg.symm
    · exact hs₀.trans hf.symm
    · exact hs₃.trans hk.symm

set_option backward.isDefEq.respectTransparency false in
/-- The three-dimensional extension criterion for the four prescribed faces
in HTT Proposition 4.4.5.20. In the canonical mapping space, `f` and `h`
represent faces 2 and 1, and `g` and `k` represent the whiskerings of faces
0 and 3. The endpoint of `k` is identified with that of `g` by the enriched
associator. The conclusion fills the original boundary in `C`. -/
theorem exists_tetrahedron_iff_endpointSquare_commutes
    {C : SSet.{u}} [C.Quasicategory] (B : (∂Δ[3] : SSet.{u}) ⟶ C) :
    let B' : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj
        (cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C)) :=
      B ≫ topologicalCoherentRealizationAdjunction.unit.app C
    ∀ {a b c d : (endpointHom B') _⦋0⦌}
      (f : Edge a b) (g : Edge b d) (h : Edge a c) (k : Edge c d),
      coherentNerveTetrahedronSide B' 1 0 = SSet.yonedaEquiv.symm f.edge →
      coherentNerveTetrahedronSide B' 0 1 = SSet.yonedaEquiv.symm g.edge →
      coherentNerveTetrahedronSide B' 0 0 = SSet.yonedaEquiv.symm h.edge →
      coherentNerveTetrahedronSide B' 1 1 = SSet.yonedaEquiv.symm k.edge →
      ((∃ s : (Δ[3] : SSet.{u}) ⟶ C, (boundary 3).ι ≫ s = B) ↔
        FundamentalGroupoid.homMk f ≫ FundamentalGroupoid.homMk g =
          FundamentalGroupoid.homMk h ≫ FundamentalGroupoid.homMk k) := by
  intro B' a b c d f g h k hf hg hh hk
  have : (endpointHom B').KanComplex := singularEnrichmentHom_kanComplex _ _ _
  exact (exists_simplex_filling_boundary_iff_coherentRealization_cube B).trans
    (cubeFiller_iff_commutes B' f g h k hf hg hh hk)

/-- The object at an actual vertex of a coherent-nerve tetrahedral boundary. -/
abbrev coherentNerveTetrahedronVertex {E : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj E) (i : Fin 4) :=
  (boundaryAdjunct B).obj (boundaryVertex 2 i)

set_option backward.isDefEq.respectTransparency false in
/-- The printed two-cone equation with the associator written explicitly.
The hypotheses identify the given representatives with the sides of the
actual boundary. In the notation of HTT the two lower sides are `ρₙ` and
`αₙ`, and the upper sides are the whiskerings of `h` and `ρₙ₊₁`. -/
theorem exists_tetrahedron_iff_whiskering
    {C : SSet.{u}} [C.Quasicategory] (B : (∂Δ[3] : SSet.{u}) ⟶ C) :
    let E := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C)
    let B' : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj E :=
      B ≫ topologicalCoherentRealizationAdjunction.unit.app C
    let V := coherentNerveTetrahedronVertex B'
    let M (i j : Fin 4) := V i ⟶[SSet.{u}] V j
    ∀ (e₀₁ : (M 0 1) _⦋0⦌) (e₁₂ : (M 1 2) _⦋0⦌) (e₂₃ : (M 2 3) _⦋0⦌)
      (e₀₂ : (M 0 2) _⦋0⦌) (e₁₃ : (M 1 3) _⦋0⦌) (e₀₃ : (M 0 3) _⦋0⦌)
      (τ₀ : Edge e₁₃ (enrichedCompositionVertex e₁₂ e₂₃))
      (τ₁ : Edge e₀₃ (enrichedCompositionVertex e₀₂ e₂₃))
      (τ₂ : Edge e₀₃ (enrichedCompositionVertex e₀₁ e₁₃))
      (τ₃ : Edge e₀₂ (enrichedCompositionVertex e₀₁ e₁₂)),
      let g := enrichedCompositionEdge (Edge.id e₀₁) τ₀
      let k := enrichedCompositionEdge τ₃ (Edge.id e₂₃)
      let ha := enrichedCompositionVertex_assoc (E := E)
        (w := V 0) (x := V 1) (y := V 2) (z := V 3) e₀₁ e₁₂ e₂₃
      coherentNerveTetrahedronSide B' 1 0 = SSet.yonedaEquiv.symm τ₂.edge →
      coherentNerveTetrahedronSide B' 0 1 = SSet.yonedaEquiv.symm g.edge →
      coherentNerveTetrahedronSide B' 0 0 = SSet.yonedaEquiv.symm τ₁.edge →
      coherentNerveTetrahedronSide B' 1 1 = SSet.yonedaEquiv.symm k.edge →
      ((∃ s : (Δ[3] : SSet.{u}) ⟶ C, (boundary 3).ι ≫ s = B) ↔
        SSet.FundamentalGroupoid.homMk τ₂ ≫ SSet.FundamentalGroupoid.homMk g =
          SSet.FundamentalGroupoid.homMk τ₁ ≫ SSet.FundamentalGroupoid.homMk k ≫
            eqToHom (congrArg (fun p : (M 0 3) _⦋0⦌ ↦ SSet.FundamentalGroupoid.mk p) ha)) := by
  intro E B' V M e₀₁ e₁₂ e₂₃ e₀₂ e₁₃ e₀₃ τ₀ τ₁ τ₂ τ₃ g k ha hf hg hh hk
  let k' : Edge (enrichedCompositionVertex e₀₂ e₂₃)
      (enrichedCompositionVertex e₀₁ (enrichedCompositionVertex e₁₂ e₂₃)) :=
    Edge.mk k.edge k.src_eq (k.tgt_eq.trans ha)
  have he := homMk_comp_eqToHom k k' ha rfl
  rw [he]
  exact exists_tetrahedron_iff_endpointSquare_commutes B τ₂ g τ₁ k' hf hg hh hk

private abbrev sideSimplex {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i j : Fin 2) :=
  SSet.yonedaEquiv (coherentNerveTetrahedronSide B i j)

private theorem sideCorner {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i j : Fin 2) :
    (endpointHom B).δ j.rev (sideSimplex B 0 i) =
      (endpointHom B).δ i.rev (sideSimplex B 1 j) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← stdSimplex.δ_comp_yonedaEquiv_symm]
  simp only [sideSimplex, Equiv.symm_apply_apply, coherentNerveTetrahedronSide_eq, ← Category.assoc]
  congr 1
  apply (cancel_mono (simplicialCubeBoundary 2).ι).mp
  rw [Category.assoc, Category.assoc, endpointSquareSide_ι, endpointSquareSide_ι,
    ← Category.assoc (stdSimplex.δ _), ← Category.assoc (stdSimplex.δ _)]
  congr 1
  apply SSet.yonedaEquiv.injective
  apply Prod.ext <;> apply stdSimplex.ext <;> intro k
  all_goals fin_cases k; fin_cases i <;> fin_cases j <;> rfl

/-- The groupoid equation for the actual four sides of a tetrahedral boundary.
In diagram order, it compares face 2 followed by the whiskering of face 0
with face 1 followed by the whiskering of face 3. -/
@[no_expose] def CoherentNerveTetrahedronCommutes {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) : Prop :=
  let M := endpointHom B
  let a := M.δ 1 (sideSimplex B 1 0)
  let b := M.δ 0 (sideSimplex B 1 0)
  let c := M.δ 1 (sideSimplex B 1 1)
  let d := M.δ 0 (sideSimplex B 1 1)
  let f : Edge a b := Edge.mk (sideSimplex B 1 0) rfl rfl
  let g : Edge b d := Edge.mk (sideSimplex B 0 1) (sideCorner B 1 0) (sideCorner B 1 1)
  let h : Edge a c := Edge.mk (sideSimplex B 0 0) (sideCorner B 0 0) (sideCorner B 0 1)
  let k : Edge c d := Edge.mk (sideSimplex B 1 1) rfl rfl
  FundamentalGroupoid.homMk f ≫ FundamentalGroupoid.homMk g =
    FundamentalGroupoid.homMk h ≫ FundamentalGroupoid.homMk k

private theorem cubeFiller_iff_coherentNerveTetrahedronCommutes
    {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) [(endpointHom B).KanComplex] :
    Nonempty (CubeFillers B) ↔ CoherentNerveTetrahedronCommutes B := by
  unfold CoherentNerveTetrahedronCommutes
  dsimp only
  apply cubeFiller_iff_commutes B
  all_goals exact (Equiv.symm_apply_apply _ _).symm

/-- The tetrahedral extension criterion directly in a coherent nerve. -/
theorem exists_nerveTetrahedron_iff_coherentNerveTetrahedronCommutes
    {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) [(endpointHom B).KanComplex] :
    Nonempty (NerveFillers B) ↔ CoherentNerveTetrahedronCommutes B :=
  (fillerEquiv B).nonempty_congr.trans (cubeFiller_iff_coherentNerveTetrahedronCommutes B)

/-- Each actual tetrahedron in a triangle prism yields a commuting square
in the same enrichment as the prism. -/
theorem coherentNerveTrianglePrism_tetrahedron_commutes {D : SmallSimplicialCategory.{u}}
    (H : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ simplicialNerveFunctor.obj D) (k : Fin 3)
    (hKan : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex) :
    CoherentNerveTetrahedronCommutes ((boundary 3).ι ≫ prismSimplex k ≫ H) := by
  let t := prismSimplex k ≫ H
  let B := (boundary 3).ι ≫ t
  let : (endpointHom B).KanComplex := hKan _ _
  exact (exists_nerveTetrahedron_iff_coherentNerveTetrahedronCommutes B).1 ⟨⟨t, rfl⟩⟩

private abbrev tetraTrianglePath {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 4) :=
  trianglePath ≫ tetraFaceMap B i 0 2

set_option backward.isDefEq.respectTransparency false in
private theorem tetraTrianglePath_degenerate {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 4)
    {s : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D} {l : Fin 2}
    (h : boundary.ι i ≫ B = stdSimplex.σ l ≫ s) :
    ∃ a, tetraTrianglePath B i = SSet.const a := by
  have hp : ∃ a, coherentNerveTrianglePath (boundary.ι i ≫ B) = SSet.const a := by
    rw [h]
    exact coherentNerveTrianglePath_degenerate s l
  obtain ⟨a, ha⟩ := hp
  unfold tetraTrianglePath tetraFaceMap
  rw [← Category.assoc]
  change ∃ a, coherentNerveTrianglePath (boundary.ι i ≫ B) ≫ _ = SSet.const a
  rw [ha, SSet.const_comp]
  exact ⟨_, rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem tetraTrianglePath_to_edge {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 4)
    {b : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D}
    (t : NerveFillers b) (ht : boundary.ι i ≫ B = t.val) :
    ∃ h : (tetraVertex B (i.succAbove 0) ⟶[SSet.{u}] tetraVertex B (i.succAbove 2)) =
        endpointHom b,
      tetraTrianglePath B i ≫ eqToHom h =
        SSet.yonedaEquiv.symm (coherentNerveTriangleEdge b t).edge := by
  obtain ⟨h, hh⟩ := coherentNerveTriangleEdge_path b t
  have hh' : ∃ k, coherentNerveTrianglePath (boundary.ι i ≫ B) ≫ eqToHom k =
      SSet.yonedaEquiv.symm (coherentNerveTriangleEdge b t).edge := by
    rw [ht]
    exact ⟨h, hh.symm⟩
  obtain ⟨k, hk⟩ := hh'
  let hFace := congrArg₂ (fun x y : D ↦ x ⟶[SSet.{u}] y)
    (tetraFaceObjEq B i 0) (tetraFaceObjEq B i 2)
  refine ⟨hFace.symm.trans k, ?_⟩
  change (coherentNerveTrianglePath (boundary.ι i ≫ B) ≫ eqToHom hFace) ≫
    eqToHom (hFace.symm.trans k) = _
  rw [Category.assoc, eqToHom_trans]
  exact hk

set_option backward.isDefEq.respectTransparency false in
private theorem tetraFaceEdge_degenerate_id {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 4)
    {s : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D} {l : Fin 2}
    (h : boundary.ι i ≫ B = stdSimplex.σ l ≫ s) :
    ∃ hxy : tetraVertex B (i.succAbove l.castSucc) = tetraVertex B (i.succAbove l.succ),
      edgePath l.castSucc l.succ (Fin.castSucc_le_succ l) ≫
          tetraFaceMap B i l.castSucc l.succ =
        toUnit _ ≫ eId SSet.{u} (tetraVertex B (i.succAbove l.castSucc)) ≫
          eqToHom (congrArg (fun y : D ↦
            tetraVertex B (i.succAbove l.castSucc) ⟶[SSet.{u}] y) hxy) := by
  let j := l.castSucc
  let k := l.succ
  let F : cosimplicialThickening.{u}.obj ⦋1⦌ ⟶ D := SSet.yonedaEquiv s
  let G := cosimplicialThickening.{u}.map (SimplexCategory.σ l)
  let A : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ D := SSet.yonedaEquiv (boundary.ι i ≫ B)
  have hA : A = G ≫ F := (congrArg SSet.yonedaEquiv h).trans
    (SSet.yonedaEquiv_naturality (SimplexCategory.σ l) s).symm
  have hG : G.obj (node j) = G.obj (node k) := by
    fin_cases l <;> rfl
  let x := tetraVertex B (i.succAbove j)
  let y := tetraVertex B (i.succAbove k)
  have hx : F.obj (G.obj (node j)) = x :=
    (congrArg (fun E : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ D ↦ E.obj (node j)) hA).symm.trans
      (tetraFaceObjEq B i j)
  have hy : F.obj (G.obj (node k)) = y :=
    (congrArg (fun E : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ D ↦ E.obj (node k)) hA).symm.trans
      (tetraFaceObjEq B i k)
  refine ⟨hx.symm.trans ((congrArg F.obj hG).trans hy), ?_⟩
  have hm := RealizedCoherentBoundary.map_eq_of_eq hA.symm (node j) (node k)
  have hf : tetraFaceMap B i j k =
      G.map (node j) (node k) ≫ F.map _ _ ≫
        eqToHom (congrArg₂ (fun a b : D ↦ a ⟶[SSet.{u}] b) hx hy) := by
    unfold tetraFaceMap
    rw [← hm]
    simp only [Category.assoc, eqToHom_trans]
    rfl
  rw [hf]
  let a : Thick.{u} 1 := G.obj (node j)
  let b' : Thick.{u} 1 := G.obj (node k)
  have hg : edgePath j k (Fin.castSucc_le_succ l) ≫ G.map (node j) (node k) =
      toUnit _ ≫ eId SSet.{u} a ≫
        eqToHom (congrArg (fun z ↦ a ⟶[SSet.{u}] z) hG) := by
    have hsub (a b : Thick.{u} 1) (hab : a = b) : Subsingleton (Path a b) := by
      subst b
      exact SimplicialThickening.Path.subsingleton_of_forall_not_lt
        (fun _ h h' ↦ (lt_irrefl _) (h.trans h'))
    let _ := hsub a b' hG
    exact SimplicialThickening.hom_ext_of_subsingleton _ _
  rw [← Category.assoc (edgePath ..), hg]
  have hid (a b : cosimplicialThickening.{u}.obj ⦋1⦌) (hab : a = b)
      (x y : D) (hx : F.obj a = x) (hy : F.obj b = y) :
      (toUnit (Δ[1] : SSet.{u}) ≫ eId SSet.{u} a ≫
          eqToHom (congrArg (fun z ↦ a ⟶[SSet.{u}] z) hab)) ≫ F.map a b ≫
          eqToHom (congrArg₂ (fun p q : D ↦ p ⟶[SSet.{u}] q) hx hy) =
        toUnit _ ≫ eId SSet.{u} x ≫ eqToHom
          (congrArg (fun z : D ↦ x ⟶[SSet.{u}] z)
            (hx.symm.trans ((congrArg F.obj hab).trans hy))) := by
    subst b x y
    simp only [eqToHom_refl, Category.comp_id, Category.assoc,
      EnrichedFunctor.map_id]
  exact hid _ _ hG x y hx hy

set_option backward.isDefEq.respectTransparency false in
private theorem lift_const {A M N : SSet.{u}} (a : M _⦋0⦌) (b : N _⦋0⦌) :
    lift (SSet.const (X := A) a) (SSet.const b) = SSet.const (a, b) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, SSet.const_comp]
    rfl
  · rw [lift_snd, SSet.const_comp]
    rfl

private theorem yonedaEquiv_const_path {M : SSet.{u}} (a : M _⦋0⦌) :
    SSet.yonedaEquiv (SSet.const a : (Δ[1] : SSet.{u}) ⟶ M) = (Edge.id a).edge := by
  rw [← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), stdSimplex.yonedaEquiv_σ_comp,
    SSet.yonedaEquiv_const, Edge.id_edge]

set_option backward.isDefEq.respectTransparency false in
private theorem edgePath_const {n : ℕ} (i j : Fin (n + 1)) (h : i ≤ j) :
    ∃ a, edgePath.{u} i j h = SSet.const a := by
  refine ⟨nerveEquiv.symm (endpoint i j h), SSet.yonedaEquiv.injective ?_⟩
  rw [edgePath, Equiv.apply_symm_apply, yonedaEquiv_const_path]
  exact congrArg Edge.edge (nerve.edgeMk_id (endpoint i j h))

set_option backward.isDefEq.respectTransparency false in
private theorem lift_precompose_id {D : SmallSimplicialCategory.{u}} {A : SSet.{u}}
    {x y z : D} (h : x = y) (p : A ⟶ (y ⟶[SSet.{u}] z)) :
    lift (toUnit A ≫ eId SSet.{u} x ≫ eqToHom (congrArg (fun t ↦ x ⟶[SSet.{u}] t) h)) p ≫
        eComp SSet.{u} x y z =
      p ≫ eqToHom (congrArg (fun t ↦ t ⟶[SSet.{u}] z) h.symm) := by
  subst y
  have hLift : lift (toUnit A) p = p ≫ (λ_ (x ⟶[SSet.{u}] z)).inv := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp
  simp only [eqToHom_refl, Category.comp_id]
  rw [← lift_whiskerRight, hLift]
  simp only [Category.assoc, e_id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem lift_postcompose_id {D : SmallSimplicialCategory.{u}} {A : SSet.{u}}
    {x y z : D} (h : y = z) (p : A ⟶ (x ⟶[SSet.{u}] y)) :
    lift p (toUnit A ≫ eId SSet.{u} y ≫ eqToHom (congrArg (fun t ↦ y ⟶[SSet.{u}] t) h)) ≫
        eComp SSet.{u} x y z =
      p ≫ eqToHom (congrArg (fun t ↦ x ⟶[SSet.{u}] t) h) := by
  subst z
  have hLift : lift p (toUnit A) = p ≫ (ρ_ (x ⟶[SSet.{u}] y)).inv := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp
  simp only [eqToHom_refl, Category.comp_id]
  rw [← lift_whiskerLeft, hLift]
  simp only [Category.assoc, e_comp_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem tetraSide_postcompose_constant {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D)
    (h : ∃ a, tetraTrianglePath B 3 = SSet.const a) :
    ∃ a, coherentNerveTetrahedronSide B 1 1 = SSet.const a := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := edgePath_const.{u} (1 : Fin 3) 2 (by decide)
  change ∃ c, lift (tetraTrianglePath B 3)
      (edgePath 1 2 (by decide) ≫ tetraFaceMap B 0 1 2) ≫ _ = SSet.const c
  rw [ha, hb, SSet.const_comp, lift_const, SSet.const_comp]
  exact ⟨_, rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem tetraSide_precompose_constant {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D)
    (h : ∃ a, tetraTrianglePath B 0 = SSet.const a) :
    ∃ a, coherentNerveTetrahedronSide B 0 1 = SSet.const a := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := edgePath_const.{u} (0 : Fin 3) 1 (by decide)
  change ∃ c, lift (edgePath 0 1 (by decide) ≫ tetraFaceMap B 3 0 1)
      (tetraTrianglePath B 0) ≫ _ = SSet.const c
  rw [ha, hb, SSet.const_comp, lift_const, SSet.const_comp]
  exact ⟨_, rfl⟩

private theorem tetraSquare_map_commutes {D : SmallSimplicialCategory.{u}}
    {B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D} [(endpointHom B).KanComplex]
    (hs : CoherentNerveTetrahedronCommutes B) {M : SSet.{u}} (c : endpointHom B ⟶ M)
    {a b d e : M _⦋0⦌} (f : Edge a b) (g : Edge b e) (h : Edge a d) (k : Edge d e)
    (hf : coherentNerveTetrahedronSide B 1 0 ≫ c = SSet.yonedaEquiv.symm f.edge)
    (hg : coherentNerveTetrahedronSide B 0 1 ≫ c = SSet.yonedaEquiv.symm g.edge)
    (hh : coherentNerveTetrahedronSide B 0 0 ≫ c = SSet.yonedaEquiv.symm h.edge)
    (hk : coherentNerveTetrahedronSide B 1 1 ≫ c = SSet.yonedaEquiv.symm k.edge) :
    FundamentalGroupoid.homMk f ≫ FundamentalGroupoid.homMk g =
      FundamentalGroupoid.homMk h ≫ FundamentalGroupoid.homMk k := by
  obtain ⟨s, hside⟩ := (cubeFiller_iff_square B).1
    ((cubeFiller_iff_coherentNerveTetrahedronCommutes B).2 hs)
  have side (i j : Fin 2) : squareSide i j ≫ (s ≫ c) = coherentNerveTetrahedronSide B i j ≫ c :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) (hside i j))
  exact square_commutes f g h k (s ≫ c) ((side 1 0).trans hf) ((side 0 1).trans hg)
    ((side 0 0).trans hh) ((side 1 1).trans hk)

set_option backward.isDefEq.respectTransparency false in
private theorem tetraSide_corner_map {D : SmallSimplicialCategory.{u}}
    {B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D}
    {M : SSet.{u}} (c : endpointHom B ⟶ M) (i j : Fin 2) :
    stdSimplex.δ j.rev ≫ (coherentNerveTetrahedronSide B 0 i ≫ c) =
      stdSimplex.δ i.rev ≫ (coherentNerveTetrahedronSide B 1 j ≫ c) := by
  have h := congrArg SSet.yonedaEquiv.symm (sideCorner B i j)
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← stdSimplex.δ_comp_yonedaEquiv_symm,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  rw [← Category.assoc, ← Category.assoc, h]

private theorem edgeMap_δ {M : SSet.{u}} {a b : M _⦋0⦌} (e : Edge a b) (i : Fin 2) :
    stdSimplex.δ i ≫ SSet.yonedaEquiv.symm e.edge =
      SSet.yonedaEquiv.symm (if i = 0 then b else a) := by
  rw [stdSimplex.δ_comp_yonedaEquiv_symm]
  congr 1
  fin_cases i
  · exact e.tgt_eq
  · exact e.src_eq

private theorem const_path_eq_edge_id {M N : SSet.{u}} {p : (Δ[1] : SSet.{u}) ⟶ M}
    (hp : ∃ a, p = SSet.const a) (c : M ⟶ N) (i : Fin 2) {a : N _⦋0⦌}
    (ha : stdSimplex.δ i ≫ (p ≫ c) = SSet.yonedaEquiv.symm a) :
    p ≫ c = SSet.yonedaEquiv.symm (Edge.id a).edge := by
  obtain ⟨v, rfl⟩ := hp
  rw [SSet.const_comp, SSet.comp_const, SSet.yonedaEquiv_symm_zero] at ha
  have hv : c.app (op ⦋0⦌) v = a :=
    SSet.yonedaEquiv.symm.injective (by simpa only [SSet.yonedaEquiv_symm_zero] using ha)
  rw [SSet.const_comp, hv]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, yonedaEquiv_const_path]

set_option backward.isDefEq.respectTransparency false in
private theorem trianglePrism_face_fills {Q : SSet.{u}}
    (B : (∂Δ[2] : SSet.{u}) ⟶ Q) (H : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ Q)
    (hH : ((boundary 2).ι ▷ (Δ[1] : SSet.{u})) ≫ H = fst _ _ ≫ B)
    (p : (Δ[2] : SSet.{u}) ⟶ Δ[2] ⊗ Δ[1]) (hp : p ≫ fst _ _ = 𝟙 _) :
    (boundary 2).ι ≫ p ≫ H = B := by
  let q := lift (𝟙 (∂Δ[2] : SSet.{u})) ((boundary 2).ι ≫ p ≫ snd _ _)
  have hq : q ≫ ((boundary 2).ι ▷ (Δ[1] : SSet.{u})) = (boundary 2).ι ≫ p := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [q, Category.assoc, whiskerRight_fst, lift_fst_assoc, Category.id_comp,
        hp, Category.comp_id]
    · simp [q]
  rw [← Category.assoc, ← hq, Category.assoc, hH, lift_fst_assoc, Category.id_comp]

private abbrev triangleClass {D : SmallSimplicialCategory.{u}}
    {B : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D} (t : NerveFillers B) :=
  FundamentalGroupoid.homMk (coherentNerveTriangleEdge B t)

set_option backward.isDefEq.respectTransparency false in
private theorem prismFirstTetrahedron_class {D : SmallSimplicialCategory.{u}}
    {A : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D} [(endpointHom A).KanComplex]
    {B : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D}
    (t t' : NerveFillers B) (hs : CoherentNerveTetrahedronCommutes A)
    (h₃ : boundary.ι 3 ≫ A = t.val) (h₂ : boundary.ι 2 ≫ A = t'.val)
    (h₀ : boundary.ι 0 ≫ A = stdSimplex.σ (1 : Fin 2) ≫ boundary.ι 0 ≫ B)
    (h₁ : boundary.ι 1 ≫ A = stdSimplex.σ (1 : Fin 2) ≫ boundary.ι 1 ≫ B) :
    triangleClass t = triangleClass t' := by
  obtain ⟨e, he⟩ := tetraTrianglePath_to_edge A 2 t' h₂
  obtain ⟨_, he'⟩ := tetraTrianglePath_to_edge A 3 t h₃
  obtain ⟨hy, hid⟩ := tetraFaceEdge_degenerate_id A 0 h₀
  change tetraVertex A 2 = tetraVertex A 3 at hy
  change edgePath 1 2 (by decide) ≫ tetraFaceMap A 0 1 2 =
    toUnit _ ≫ eId SSet.{u} (tetraVertex A 2) ≫
      eqToHom (congrArg (fun z : D ↦ tetraVertex A 2 ⟶[SSet.{u}] z) hy) at hid
  let c : endpointHom A ⟶ endpointHom B := eqToHom e
  let p := coherentNerveTriangleEdge B t
  let q := coherentNerveTriangleEdge B t'
  have hf : coherentNerveTetrahedronSide A 1 0 ≫ c = SSet.yonedaEquiv.symm q.edge := he
  have hk : coherentNerveTetrahedronSide A 1 1 ≫ c = SSet.yonedaEquiv.symm p.edge := by
    change (lift (tetraTrianglePath A 3) (edgePath 1 2 (by decide) ≫ tetraFaceMap A 0 1 2) ≫
      eComp SSet.{u} (tetraVertex A 0) (tetraVertex A 2) (tetraVertex A 3)) ≫ eqToHom e = _
    rw [hid, lift_postcompose_id (D := D) (x := tetraVertex A 0) hy (tetraTrianglePath A 3),
      Category.assoc, eqToHom_trans]
    exact he'
  have hg := const_path_eq_edge_id
    (tetraSide_precompose_constant A (tetraTrianglePath_degenerate A 0 h₀)) c 1
    ((tetraSide_corner_map c 1 0).trans (by rw [hf]; exact edgeMap_δ q 0))
  have hh := const_path_eq_edge_id
    (show ∃ a, coherentNerveTetrahedronSide A 0 0 = SSet.const a from
      tetraTrianglePath_degenerate A 1 h₁) c 1
    ((tetraSide_corner_map c 0 0).trans (by rw [hf]; exact edgeMap_δ q 1))
  simpa only [FundamentalGroupoid.homMk_id, Category.id_comp, Category.comp_id] using
    (tetraSquare_map_commutes hs c q (Edge.id _) (Edge.id _) p hf hg hh hk).symm

set_option backward.isDefEq.respectTransparency false in
private theorem prismMiddleTetrahedron_class {D : SmallSimplicialCategory.{u}}
    {A : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D} [(endpointHom A).KanComplex]
    {B : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D}
    (t t' : NerveFillers B) (hs : CoherentNerveTetrahedronCommutes A)
    (h₂ : boundary.ι 2 ≫ A = t.val) (h₁ : boundary.ι 1 ≫ A = t'.val)
    (h₀ : boundary.ι 0 ≫ A = stdSimplex.σ (0 : Fin 2) ≫ boundary.ι 0 ≫ B)
    (h₃ : boundary.ι 3 ≫ A = stdSimplex.σ (1 : Fin 2) ≫ boundary.ι 2 ≫ B) :
    triangleClass t = triangleClass t' := by
  obtain ⟨e, he⟩ := tetraTrianglePath_to_edge A 2 t h₂
  obtain ⟨_, he'⟩ := tetraTrianglePath_to_edge A 1 t' h₁
  let c : endpointHom A ⟶ endpointHom B := eqToHom e
  let p := coherentNerveTriangleEdge B t
  let q := coherentNerveTriangleEdge B t'
  have hf : coherentNerveTetrahedronSide A 1 0 ≫ c = SSet.yonedaEquiv.symm p.edge := he
  have hh : coherentNerveTetrahedronSide A 0 0 ≫ c = SSet.yonedaEquiv.symm q.edge := he'
  have hg := const_path_eq_edge_id
    (tetraSide_precompose_constant A (tetraTrianglePath_degenerate A 0 h₀)) c 1
    ((tetraSide_corner_map c 1 0).trans (by rw [hf]; exact edgeMap_δ p 0))
  have hk := const_path_eq_edge_id
    (tetraSide_postcompose_constant A (tetraTrianglePath_degenerate A 3 h₃)) c 1
    ((tetraSide_corner_map c 0 1).symm.trans (by rw [hh]; exact edgeMap_δ q 0))
  simpa only [FundamentalGroupoid.homMk_id, Category.comp_id] using
    tetraSquare_map_commutes hs c p (Edge.id _) q (Edge.id _) hf hg hh hk

set_option backward.isDefEq.respectTransparency false in
private theorem prismLastTetrahedron_class {D : SmallSimplicialCategory.{u}}
    {A : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D} [(endpointHom A).KanComplex]
    {B : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D}
    (t t' : NerveFillers B) (hs : CoherentNerveTetrahedronCommutes A)
    (h₁ : boundary.ι 1 ≫ A = t.val) (h₀ : boundary.ι 0 ≫ A = t'.val)
    (h₃ : boundary.ι 3 ≫ A = stdSimplex.σ (0 : Fin 2) ≫ boundary.ι 2 ≫ B)
    (h₂ : boundary.ι 2 ≫ A = stdSimplex.σ (0 : Fin 2) ≫ boundary.ι 1 ≫ B) :
    triangleClass t = triangleClass t' := by
  obtain ⟨e, he⟩ := tetraTrianglePath_to_edge A 1 t h₁
  obtain ⟨_, he'⟩ := tetraTrianglePath_to_edge A 0 t' h₀
  obtain ⟨hx, hid⟩ := tetraFaceEdge_degenerate_id A 3 h₃
  change tetraVertex A 0 = tetraVertex A 1 at hx
  change edgePath 0 1 (by decide) ≫ tetraFaceMap A 3 0 1 =
    toUnit _ ≫ eId SSet.{u} (tetraVertex A 0) ≫
      eqToHom (congrArg (fun z : D ↦ tetraVertex A 0 ⟶[SSet.{u}] z) hx) at hid
  let c : endpointHom A ⟶ endpointHom B := eqToHom e
  let p := coherentNerveTriangleEdge B t
  let q := coherentNerveTriangleEdge B t'
  have hh : coherentNerveTetrahedronSide A 0 0 ≫ c = SSet.yonedaEquiv.symm p.edge := he
  have hg : coherentNerveTetrahedronSide A 0 1 ≫ c = SSet.yonedaEquiv.symm q.edge := by
    change (lift (edgePath 0 1 (by decide) ≫ tetraFaceMap A 3 0 1) (tetraTrianglePath A 0) ≫
      eComp SSet.{u} (tetraVertex A 0) (tetraVertex A 1) (tetraVertex A 3)) ≫ eqToHom e = _
    rw [hid, lift_precompose_id (D := D) (z := tetraVertex A 3) hx (tetraTrianglePath A 0),
      Category.assoc, eqToHom_trans]
    exact he'
  have hf := const_path_eq_edge_id
    (show ∃ a, coherentNerveTetrahedronSide A 1 0 = SSet.const a from
      tetraTrianglePath_degenerate A 2 h₂) c 1
    ((tetraSide_corner_map c 0 0).symm.trans (by rw [hh]; exact edgeMap_δ p 1))
  have hk := const_path_eq_edge_id
    (tetraSide_postcompose_constant A (tetraTrianglePath_degenerate A 3 h₃)) c 0
    ((tetraSide_corner_map c 1 1).symm.trans (by rw [hg]; exact edgeMap_δ q 0))
  simpa only [FundamentalGroupoid.homMk_id, Category.id_comp, Category.comp_id] using
    (tetraSquare_map_commutes hs c (Edge.id _) q p (Edge.id _) hf hg hh hk).symm

set_option backward.isDefEq.respectTransparency false in
/-- A prism fixing the entire boundary preserves the class of the oriented
long-Hom edge in the fundamental groupoid of the same `endpointHom B`. -/
theorem coherentNerveTriangleClass_eq_of_prism {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (s t : NerveFillers B)
    (H : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ simplicialNerveFunctor.obj D)
    (h₀ : SSet.ι₀ ≫ H = s.val) (h₁ : SSet.ι₁ ≫ H = t.val)
    (hH : ((boundary 2).ι ▷ (Δ[1] : SSet.{u})) ≫ H = fst _ _ ≫ B)
    (hKan : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex) :
    FundamentalGroupoid.homMk (coherentNerveTriangleEdge B s) =
      FundamentalGroupoid.homMk (coherentNerveTriangleEdge B t) := by
  let T (k : Fin 3) := prismSimplex k ≫ H
  let A (k : Fin 3) := (boundary 3).ι ≫ T k
  have face (k : Fin 3) (i : Fin 4) : boundary.ι i ≫ A k = stdSimplex.δ i ≫ T k :=
    boundary.ι_ι_assoc i (T k)
  obtain ⟨hFirst, hShared₂, hShared₁, hLast, _⟩ := trianglePrism_tetrahedra B H hH
  let s₂ : NerveFillers B := ⟨stdSimplex.δ 2 ≫ T 2, by
    dsimp only [T]
    rw [← Category.assoc (stdSimplex.δ 2)]
    exact trianglePrism_face_fills B H hH (stdSimplex.δ 2 ≫ prismSimplex 2)
      (prism_comp_face_fst 2 2 (𝟙 _) (fun j ↦ by fin_cases j <;> rfl))⟩
  let s₁ : NerveFillers B := ⟨stdSimplex.δ 1 ≫ T 1, by
    dsimp only [T]
    rw [← Category.assoc (stdSimplex.δ 1)]
    exact trianglePrism_face_fills B H hH (stdSimplex.δ 1 ≫ prismSimplex 1)
      (prism_comp_face_fst 1 1 (𝟙 _) (fun j ↦ by fin_cases j <;> rfl))⟩
  have degenerate (k : Fin 3) (i : Fin 4) (j : Fin 3) (l : Fin 2)
      (h : ∀ a : Fin 3, (prismWalk k (i.succAbove a)).1 =
        (SSet.yonedaEquiv (stdSimplex.σ l ≫ stdSimplex.δ j : (Δ[2] : SSet.{u}) ⟶ Δ[2])) a) :
      boundary.ι i ≫ A k = stdSimplex.σ l ≫ boundary.ι j ≫ B :=
    (face k i).trans (trianglePrism_degenerate_face B H hH k i j l
      (prism_comp_face_fst k i _ h))
  have commutes (k : Fin 3) : CoherentNerveTetrahedronCommutes (A k) :=
    coherentNerveTrianglePrism_tetrahedron_commutes H k hKan
  calc
    triangleClass s = triangleClass s₂ := by
      let _ : (endpointHom (A 2)).KanComplex := hKan _ _
      exact prismFirstTetrahedron_class s s₂ (commutes 2)
        ((face 2 3).trans (hFirst.trans h₀)) (face 2 2)
        (degenerate 2 0 0 1 (fun j ↦ by fin_cases j <;> rfl))
        (degenerate 2 1 1 1 (fun j ↦ by fin_cases j <;> rfl))
    _ = triangleClass s₁ := by
      let _ : (endpointHom (A 1)).KanComplex := hKan _ _
      exact prismMiddleTetrahedron_class s₂ s₁ (commutes 1)
        ((face 1 2).trans hShared₂.symm) (face 1 1)
        (degenerate 1 0 0 0 (fun j ↦ by fin_cases j <;> rfl))
        (degenerate 1 3 2 1 (fun j ↦ by fin_cases j <;> rfl))
    _ = triangleClass t := by
      let _ : (endpointHom (A 0)).KanComplex := hKan _ _
      exact prismLastTetrahedron_class s₁ t (commutes 0)
        ((face 0 1).trans hShared₁.symm) ((face 0 0).trans (hLast.trans h₁))
        (degenerate 0 3 2 0 (fun j ↦ by fin_cases j <;> rfl))
        (degenerate 0 2 1 0 (fun j ↦ by fin_cases j <;> rfl))

set_option backward.isDefEq.respectTransparency false in
/-- A prescribed long-Hom class is represented by the image of a literal
triangle of the quasicategory with all three edges fixed. -/
theorem exists_triangle_realizing_coherentRealization_class
    {C : SSet.{u}} [C.Quasicategory] (b : (∂Δ[2] : SSet.{u}) ⟶ C)
    (h : let B := b ≫ topologicalCoherentRealizationAdjunction.unit.app C
      SSet.FundamentalGroupoid.mk (coherentNerveTriangleEndpoint
        (D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C)) B 1) ⟶
      SSet.FundamentalGroupoid.mk (coherentNerveTriangleEndpoint
        (D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C)) B 0)) :
    let η := topologicalCoherentRealizationAdjunction.unit.app C
    let B := b ≫ η
    ∃ (s : (Δ[2] : SSet.{u}) ⟶ C) (hs : (boundary 2).ι ≫ s = b),
      FundamentalGroupoid.homMk (coherentNerveTriangleEdge
        (D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C)) B
        ⟨s ≫ η, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ η) hs)⟩) = h := by
  obtain ⟨s, hs, t, ht, H, h₀, h₁, hH⟩ :=
    exists_triangle_with_coherentRealization_representative b h
  refine ⟨s, hs, ?_⟩
  let D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C)
  let η := topologicalCoherentRealizationAdjunction.unit.app C
  let s' : NerveFillers (D := D) (b ≫ η) :=
    ⟨s ≫ η, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ η) hs)⟩
  exact (coherentNerveTriangleClass_eq_of_prism _ s' t H h₀ h₁ hH
    (fun x y ↦ singularEnrichmentHom_kanComplex _ x y)).trans ht

/-- The tetrahedral extension criterion in the canonical coherent
realization model of a quasicategory, with the entire boundary fixed. -/
theorem exists_tetrahedron_iff_coherentNerveTetrahedronCommutes
    {C : SSet.{u}} [C.Quasicategory] (B : (∂Δ[3] : SSet.{u}) ⟶ C) :
    (∃ s : (Δ[3] : SSet.{u}) ⟶ C, (boundary 3).ι ≫ s = B) ↔
      CoherentNerveTetrahedronCommutes
        (D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C))
        (B ≫ topologicalCoherentRealizationAdjunction.unit.app C) := by
  let E := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C)
  let B' : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj E :=
    B ≫ topologicalCoherentRealizationAdjunction.unit.app C
  let : (endpointHom B').KanComplex := singularEnrichmentHom_kanComplex _ _ _
  exact (exists_simplex_filling_boundary_iff_coherentRealization_cube B).trans
    (cubeFiller_iff_coherentNerveTetrahedronCommutes B')

end Tetrahedron

section WhiskeringSequence

variable {G : Type v} [Groupoid.{u} G]

/-- The sequence of comparison isomorphisms in HTT Proposition 4.4.5.20,
printed pp. 312–313. Here `R` is whiskering by the endomorphism, and `δ`
is whiskering by its chosen triangle class, with the associator included.
The equality between the two whiskerings of `δ` expresses coherence. -/
theorem exists_whiskering_comparison_sequence (R : G ⥤ G) (δ : R ⟶ R ⋙ R)
    (hδ : ∀ x, δ.app (R.obj x) = R.map (δ.app x))
    (φ : ℕ → G) (α : ∀ n, φ n ⟶ R.obj (φ (n + 1))) :
    ∃ ρ : ∀ n, φ n ⟶ R.obj (φ 0),
      ∀ n, ρ n ≫ δ.app (φ 0) = α n ≫ R.map (ρ (n + 1)) := by
  let Good {x y : G} (β : R.obj x ⟶ R.obj y) : Prop :=
    β ≫ δ.app y = δ.app x ≫ R.map β
  have goodδ (x : G) : Good (x := x) (y := R.obj x) (δ.app x) := by
    dsimp only [Good]
    rw [hδ]
  have goodMap {x y : G} (f : x ⟶ y) : Good (x := x) (y := y) (R.map f) :=
    δ.naturality f
  have goodComp {x y z : G} {a : R.obj x ⟶ R.obj y} {b : R.obj y ⟶ R.obj z}
      (ha : Good (x := x) (y := y) a) (hb : Good (x := y) (y := z) b) :
      Good (x := x) (y := z) (a ≫ b) := by
    dsimp only [Good] at ha hb ⊢
    rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc, R.map_comp]
  let β (n : ℕ) : R.obj (φ (n + 1)) ⟶ R.obj (φ 0) :=
    Nat.rec (motive := fun n ↦ R.obj (φ (n + 1)) ⟶ R.obj (φ 0))
      (R.map (α 1 ≫ δ.app (φ 2) ≫ R.map (inv (α 1)) ≫ inv (α 0)))
      (fun n b ↦ δ.app (φ (n + 2)) ≫ R.map (inv (α (n + 1))) ≫ b) n
  have goodβ (n : ℕ) : Good (x := φ (n + 1)) (y := φ 0) (β n) := by
    induction n with
    | zero => exact goodMap _
    | succ n ih => exact goodComp (goodδ _) (goodComp (goodMap _) ih)
  have step (n : ℕ) : β n ≫ δ.app (φ 0) = R.map (α (n + 1)) ≫ R.map (β (n + 1)) := by
    calc
      β n ≫ δ.app (φ 0) =
          R.map (α (n + 1)) ≫ inv (δ.app (φ (n + 2))) ≫ β (n + 1) ≫ δ.app (φ 0) := by
        rw [show β (n + 1) = δ.app (φ (n + 2)) ≫ R.map (inv (α (n + 1))) ≫ β n from rfl]
        simp only [Category.assoc, IsIso.inv_hom_id_assoc, ← R.map_comp_assoc,
          IsIso.hom_inv_id, R.map_id, Category.id_comp]
      _ = R.map (α (n + 1)) ≫ R.map (β (n + 1)) := by
        rw [show β (n + 1) ≫ δ.app (φ 0) =
          δ.app (φ (n + 2)) ≫ R.map (β (n + 1)) from goodβ (n + 1)]
        rw [IsIso.inv_hom_id_assoc]
  refine ⟨fun n ↦ α n ≫ β n, fun n ↦ ?_⟩
  change (α n ≫ β n) ≫ δ.app (φ 0) = α n ≫ R.map (α (n + 1) ≫ β (n + 1))
  rw [Category.assoc, step]
  exact congrArg (α n ≫ ·) (R.map_comp (α (n + 1)) (β (n + 1))).symm

end WhiskeringSequence

set_option backward.isDefEq.respectTransparency false in
/-- The retraction step of HTT Proposition 4.4.5.20 (printed p. 311).
Once the comparison cone gives an edge back to the colimit cone, initiality
gives a literal triangle from the colimit cone through the other cone and
back. Projection sends this triangle to the retract of the two cone points
and retains the prescribed comparison edge. -/
theorem exists_retraction_triangle_of_colimit_comparison {K C : SSet.{u}} [C.Quasicategory]
    {p : K ⟶ C} {c d : (simplicialUndercategory p) _⦋0⦌} (hc : IsInfinityColimit p c)
    (r : Edge d c) :
    ∃ i : Edge c d, Nonempty (Edge.CompStruct i r (Edge.id c)) := by
  let U := simplicialUndercategory p
  let _ : U.Quasicategory := quasicategory_simplicialUndercategory p
  obtain ⟨h⟩ := hc.isHInitial.isInitial_homotopyCategory
  let E := toEdgeHomotopyCategory U
  let f := h.to (SSet.HomotopyCategory.mk d)
  obtain ⟨i, hi⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective (E.map f)
  refine ⟨Edge.ofTruncated i, ⟨Edge.CompStruct.ofTruncated
    (SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac ?_)⟩⟩
  have hfac := congrArg E.map
    (h.hom_ext (f ≫ SSet.HomotopyCategory.homMk r) (SSet.HomotopyCategory.homMk (Edge.id c)))
  change E.map (f ≫ SSet.HomotopyCategory.homMk r) =
    E.map (SSet.HomotopyCategory.homMk (Edge.id c)) at hfac
  rw [Functor.map_comp, ← hi] at hfac
  change SSet.Truncated.HomotopyCategory₂.homMk i ≫
    (homotopyCategoryIsoEdgeHomotopyCategory U).hom.toFunctor.map (SSet.HomotopyCategory.homMk r) =
    (homotopyCategoryIsoEdgeHomotopyCategory U).hom.toFunctor.map
      (SSet.HomotopyCategory.homMk (Edge.id c)) at hfac
  rw [homotopyCategoryIsoEdgeHomotopyCategory_hom_map,
    homotopyCategoryIsoEdgeHomotopyCategory_hom_map] at hfac
  exact hfac

set_option backward.isDefEq.respectTransparency false in
/-- An Idem extension in the ambient simplicial set descends to the full
subcategory containing the original loop, with its restriction still equal
to the prescribed edge. Idem has only one vertex. -/
theorem exists_idem_extension_of_fullSubcategory {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) {x : (fullSubcategory C P : SSet.{u}) _⦋0⦌}
    (e : Edge x x)
    (h : ∃ F : (Idem : SSet.{u}) ⟶ C, SSet.yonedaEquiv.symm (idemChainE 1) ≫ F =
      SSet.yonedaEquiv.symm e.edge ≫ (fullSubcategory C P).ι) :
    ∃ G : (Idem : SSet.{u}) ⟶ (fullSubcategory C P : SSet.{u}),
      SSet.yonedaEquiv.symm (idemChainE 1) ≫ G = SSet.yonedaEquiv.symm e.edge := by
  obtain ⟨F, hF⟩ := h
  let i : (Δ[1] : SSet.{u}) ⟶ Idem := SSet.yonedaEquiv.symm (idemChainE 1)
  have hs : stdSimplex.δ 1 ≫ i ≫ F = SSet.const (X := Δ[0]) x.val := by
    rw [hF, ← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq,
      SSet.yonedaEquiv_symm_zero, SSet.const_comp]
    rfl
  have hVert (v : (Idem : SSet.{u}) _⦋0⦌) : F.app (op ⦋0⦌) v = x.val := by
    have hv : SSet.yonedaEquiv (stdSimplex.δ 1 ≫ i) = v :=
      ComposableArrows.ext₀ (Subsingleton.elim _ _)
    have hv' := congrArg SSet.yonedaEquiv hs
    rw [← Category.assoc, SSet.yonedaEquiv_comp, hv, SSet.yonedaEquiv_const] at hv'
    exact hv'
  have hRange : Subcomplex.range F ≤ fullSubcategory C P :=
    range_le_fullSubcategory_of_vertices P F fun v ↦ by
      rw [hVert]
      exact (mem_fullSubcategory_obj_zero P x.val).1 x.property
  refine ⟨Subcomplex.lift F hRange, (cancel_mono (fullSubcategory C P).ι).1 ?_⟩
  rw [Category.assoc, Subcomplex.lift_ι]
  exact hF

end
end HigherToposTheory
