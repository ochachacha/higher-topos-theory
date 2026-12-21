module

public import HigherToposTheory.Chapter2.LowKanTruncation
public import HigherToposTheory.Chapter5.AbelianGroupDiscretePresheafFaithfulness
import all HigherToposTheory.Chapter1.SimplicialGeometricComponents
import all HigherToposTheory.Chapter5.AbelianGroupDiscretePresheafFaithfulness

/-!
# Coherent discrete components for the abelian-group Ind comparison

The map on a Kan mapping object is the function on components of any vertex
of a family. This uses the actual simplicial enrichment of the category of spaces.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory CartesianMonoidalCategory
  MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section


private abbrev vertexPoint {K : SSet.{u}} (v : K _⦋0⦌) : (𝟙_ SSet.{u}) ⟶ K :=
  SSet.const v

private theorem point_app {K : SSet.{u}} (v : K _⦋0⦌) :
    (vertexPoint v).app (op ⦋0⦌) PUnit.unit = v := by
  change K.map (⦋0⦌.const ⦋0⦌ 0).op v = v
  rw [Subsingleton.elim (⦋0⦌.const ⦋0⦌ 0) (𝟙 _)]
  simp

private theorem point_surjective (K : SSet.{u}) :
    Function.Surjective (vertexPoint (K := K)) := by
  intro q
  use q.app (op ⦋0⦌) PUnit.unit
  ext n x
  obtain ⟨n⟩ := n
  obtain ⟨⟩ := x
  exact (ConcreteCategory.congr_hom (q.naturality (n.const ⦋0⦌ 0).op) PUnit.unit).symm

private theorem disc_hom_ext {K : SSet.{u}} {A : Type u} {f g : K ⟶ ((SimplicialObject.const (Type u)).obj A)}
    (h : ∀ q : (𝟙_ SSet.{u}) ⟶ K, q ≫ f = q ≫ g) : f = g := by
  ext n x
  let δ := (⦋0⦌.const n.unop 0).op
  have hf := ConcreteCategory.congr_hom (f.naturality δ) x
  have hg := ConcreteCategory.congr_hom (g.naturality δ) x
  exact hf.symm.trans ((by
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app
      (h (vertexPoint (K.map δ x))) (op ⦋0⦌)) PUnit.unit
    simpa only [NatTrans.comp_app, types_comp_apply, point_app] using e :
      f.app (op ⦋0⦌) (K.map δ x) = g.app (op ⦋0⦌) (K.map δ x)).trans hg)


/-- The Kan map classified by a vertex of the enriched Hom. -/
def kanHomVertex {X Y : KanCat.{u}} (v : ((X ⟶[SSet.{u}] Y)) _⦋0⦌) : X ⟶ Y :=
  (eHomEquiv SSet.{u}).symm (vertexPoint v)

private def evalAt {X Y : KanCat.{u}} (x : X.obj _⦋0⦌) : (X ⟶[SSet.{u}] Y) ⟶ Y.obj :=
  lift (SSet.const x) (𝟙 _) ≫ uncurry (𝟙 ((ihom X.obj).obj Y.obj))

private theorem evalAt_vertex {X Y : KanCat.{u}} (x : X.obj _⦋0⦌)
    (v : ((X ⟶[SSet.{u}] Y)) _⦋0⦌) :
    (evalAt x).app (op ⦋0⦌) v = (kanHomVertex v).hom.app (op ⦋0⦌) x := by
  change (uncurry (𝟙 ((ihom X.obj).obj Y.obj))).app (op ⦋0⦌)
      ((vertexPoint x).app (op ⦋0⦌) PUnit.unit, v) =
    (uncurry' (vertexPoint v)).app (op ⦋0⦌) x
  have h := uncurry_natural_left (vertexPoint v) (𝟙 ((ihom X.obj).obj Y.obj))
  have e : vertexPoint v ≫ 𝟙 ((ihom X.obj).obj Y.obj) = vertexPoint v := Category.comp_id _
  rw [e] at h
  rw [uncurry']
  erw [h]
  rw [point_app]
  change _ = (uncurry (𝟙 ((ihom X.obj).obj Y.obj))).app (op ⦋0⦌)
    (x, (vertexPoint v).app (op ⦋0⦌) PUnit.unit)
  rw [point_app]

private theorem vertexHom_components_eq {X Y : KanCat.{u}} {v w : ((X ⟶[SSet.{u}] Y)) _⦋0⦌}
    (e : ((X ⟶[SSet.{u}] Y)).Edge v w) : mapπ₀ (kanHomVertex v).hom = mapπ₀ (kanHomVertex w).hom := by
  funext a
  induction a using π₀.rec with
  | mk x =>
    rw [mapπ₀_mk, mapπ₀_mk, ← evalAt_vertex, ← evalAt_vertex]
    exact π₀.sound (e.map (evalAt x))

private def componentFunction (X Y : KanCat.{u}) : π₀ ((X ⟶[SSet.{u}] Y)) → (π₀ X.obj → π₀ Y.obj) :=
  π₀.lift (fun v ↦ mapπ₀ (kanHomVertex v).hom) (fun _ _ e ↦ vertexHom_components_eq e)

/-- The function on components of a family of Kan maps, as a map to a constant simplicial set. -/
def kanComponentFunctions (X Y : KanCat.{u}) : (X ⟶[SSet.{u}] Y) ⟶ ((SimplicialObject.const (Type u)).obj (π₀ X.obj → π₀ Y.obj)) :=
  componentLabel _ ≫ (SimplicialObject.const (Type u)).map (↾componentFunction X Y)

/-- The value of the family comparison is the ordinary component map at any chosen vertex. -/
theorem kanComponentFunctions_app_vertex (X Y : KanCat.{u}) {n : SimplexCategoryᵒᵖ}
    (s : ((X ⟶[SSet.{u}] Y)).obj n) (i : ⦋0⦌ ⟶ n.unop) :
    (kanComponentFunctions X Y).app n s = mapπ₀ (kanHomVertex (((X ⟶[SSet.{u}] Y)).map i.op s)).hom := by
  have h := ConcreteCategory.congr_hom ((kanComponentFunctions X Y).naturality i.op) s
  change (kanComponentFunctions X Y).app (op ⦋0⦌) (((X ⟶[SSet.{u}] Y)).map i.op s) = _ at h
  refine h.symm.trans ?_
  let v := (X ⟶[SSet.{u}] Y).map i.op s
  unfold kanComponentFunctions
  change componentFunction X Y (π₀.mk ((X ⟶[SSet.{u}] Y).map (⦋0⦌.const ⦋0⦌ 0).op v)) =
    mapπ₀ (kanHomVertex v).hom
  rw [Subsingleton.elim (⦋0⦌.const ⦋0⦌ 0) (𝟙 _)]
  simp [componentFunction]

/-- The actual enriched Hom map to the constant Kan complexes of components. -/
def kanComponentHom (X Y : KanCat.{u}) :
    (X ⟶[SSet.{u}] Y) ⟶ (discreteKan (π₀ X.obj) ⟶[SSet.{u}] discreteKan (π₀ Y.obj)) :=
  kanComponentFunctions X Y ≫ (discreteKanHomIso _ _).hom

end

end HigherToposTheory
