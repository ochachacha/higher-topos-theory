module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.FundamentalGroupoidComparison
public import HigherToposTheory.Chapter1.SimplicialNerve
public import HigherToposTheory.Chapter4.Idempotents
public import HigherToposTheory.Chapter4.CoherentNerveUnitEquivalence
public import HigherToposTheory.Chapter5.CoherentNerveBoundaryFillers
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
public import LeanFormalizations.Quasicategories.SimplicialSquareGluing
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic

/-!
# The mapping-space triangle of a coherent idempotent

The forward implication of HTT Proposition 4.4.5.20 (April 2017, pp. 310–311),
in the coherent nerve model. The long Hom of the actual 3-simplex contains the
square whose sides are the four triangular faces, with the two upper sides
given by composition with the original edge. The endpoint-path calculation
generalizes the one in `Chapter4.IntervalIdempotentObstruction`.

For the converse the coherent isomorphism gives an actual square in the
endomorphism mapping space. The endpoint filler equivalence also gives a
way to return a cube filler to the original quasicategory with its boundary
fixed. The remaining comparison for the source proof is with the
endpoint boundary of the four prescribed triangles `σ'`, `σₙ`, `τₙ`, and
`τₙ₊₁`, in faces 3, 2, 1, and 0 respectively. The two-cone argument
continues on printed p. 313 (PDF p. 331).
-/

@[expose] public section

open CategoryTheory Opposite SSet MonoidalCategory CartesianMonoidalCategory
open CategoryTheory.EnrichedCategory LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

variable {D : Type v} [Category.{u} D] [SimplicialCategory D]

/-- Composition of two vertices of an enriched endomorphism space, in diagram order. -/
def enrichedEndomorphismComp {x : D} (a b : (x ⟶[SSet.{u}] x) _⦋0⦌) :
    (x ⟶[SSet.{u}] x) _⦋0⦌ :=
  (eComp SSet.{u} x x x).app (op ⦋0⦌) (a, b)

/-- The edge obtained by applying enriched composition to a pair of edges. -/
def enrichedEndomorphismEdgeComp {x : D} {a b c d : (x ⟶[SSet.{u}] x) _⦋0⦌}
    (f : Edge a b) (g : Edge c d) :
    Edge (enrichedEndomorphismComp a c) (enrichedEndomorphismComp b d) :=
  (Edge.ofTruncated (f.toTruncated.tensor g.toTruncated)).map (eComp SSet.{u} x x x)

/-- On vertices, the enriched associator is induced by the associator of the
cartesian product of simplicial sets. -/
theorem enrichedEndomorphismComp_assoc {x : D} (a b c : (x ⟶[SSet.{u}] x) _⦋0⦌) :
    enrichedEndomorphismComp (enrichedEndomorphismComp a b) c =
      enrichedEndomorphismComp a (enrichedEndomorphismComp b c) :=
  congrArg (fun f ↦ f.app (op ⦋0⦌) ((a, b), c)) (e_assoc' SSet.{u} x x x x).symm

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


open MorphismProperty in
/-- A simplex that fills a prescribed boundary after a categorical equivalence
gives a simplex filling that same boundary in the source quasicategory. In
particular, the coherent realization unit can be used with all four faces of
a tetrahedron fixed. -/
private theorem exists_simplex_filling_boundary_of_isCategoricalEquivalence
    {C Q : SSet.{u}} [C.Quasicategory] {f : C ⟶ Q} (hf : SimplicialMap.IsCategoricalEquivalence f)
    {n : ℕ} (b : (∂Δ[n] : SSet.{u}) ⟶ C) (t : (Δ[n] : SSet.{u}) ⟶ Q)
    (ht : (boundary n).ι ≫ t = b ≫ f) :
    ∃ s : (Δ[n] : SSet.{u}) ⟶ C, (boundary n).ι ≫ s = b := by
  let F := factorizationData (monomorphisms SSet.{u}) trivialKanFibrations f
  have hp : (monomorphisms SSet.{u}).rlp F.p := by
    rw [SSet.rlp_monomorphisms]
    exact F.hp
  have hcomp : SimplicialMap.IsCategoricalEquivalence (F.i ≫ F.p) := by
    rw [F.fac]
    exact hf
  have hi := (SimplicialMap.IsCategoricalEquivalence.of_rlp_monomorphisms hp).of_postcomp hcomp
  let : Mono F.i := F.hi
  obtain ⟨r, hr⟩ := extends_of_mono_categoricalEquivalence F.i
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1 hi) (𝟙 C)
  have sq : CommSq (b ≫ F.i) (boundary n).ι F.p t := by
    constructor
    rw [Category.assoc, F.fac, ht]
  obtain ⟨l⟩ := ((hp _ (inferInstance : Mono (boundary n).ι)).sq_hasLift sq).exists_lift
  exact ⟨l.l ≫ r, by rw [← Category.assoc, l.fac_left, Category.assoc, hr, Category.comp_id]⟩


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
  let E := fillerEquiv (D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj C))
    (b ≫ η)
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨E ⟨s ≫ η, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ η) hs)⟩⟩
  · rintro ⟨t⟩
    exact exists_simplex_filling_boundary_of_isCategoricalEquivalence (C := C)
      (topologicalCoherentRealizationUnit_isCategoricalEquivalence C) b (E.symm t).val (E.symm t).prop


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
