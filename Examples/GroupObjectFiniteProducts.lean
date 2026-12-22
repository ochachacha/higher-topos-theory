module

import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter7.GroupObjectFiniteProducts
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Examples for HTT Corollary 7.2.2.5

We work with nerves of the linear orders `Fin 3 = {0 < 1 < 2}` and `Fin 2 = {0 < 1}`.

1. **A moving finite-product-preserving functor.** The monotone map
   `collapse : Fin 3 → Fin 2`, `0 ↦ 0`, `1 ↦ 0`, `2 ↦ 1`, is non-constant and is a right adjoint
   (Galois connection with `0 ↦ 0`, `1 ↦ 2`), hence preserves finite products as an ordinary functor.
   By the ordinary-category bridge `preservesFiniteProductDiagrams_nerveMap`, its nerve preserves
   finite product diagrams, and by **HTT Corollary 7.2.2.5** it carries the group object of
   `nerve (Fin 3)` concentrated at `2` to a group object of `nerve (Fin 2)`, now concentrated at
   the different vertex `1`. The induced functor `Grp(N(Fin 3)) ⟶ Grp(N(Fin 2))` is
   `groupObjectsMapOfPreservesFiniteProducts`.
2. **Negative control.** The inclusion `Fin 2 ↪ Fin 3` (`i ↦ i.castSucc`) preserves binary
   products (minima) but not the final object: it carries the group object of `nerve (Fin 2)`
   concentrated at `1` to the constant simplicial object at `1` of `nerve (Fin 3)`, which is a
   groupoid object but *not* a group object. So the finite-product hypothesis (including its empty
   case) cannot be dropped from Corollary 7.2.2.5.
-/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.GroupObjectFiniteProducts

noncomputable section

/-! ### Constant simplicial objects in nerves of partial orders -/

/-- `Pᵒᵖ` and `Pᵒᵈ` are isomorphic as categories. -/
private def opIsoOrderDual (P : Type) [PartialOrder P] : Cat.of Pᵒᵖ ≅ Cat.of Pᵒᵈ where
  hom := (CategoryTheory.Functor.mk (fun x ↦ OrderDual.toDual x.unop)
    (fun f ↦ homOfLE f.unop.le) (fun _ ↦ rfl) (fun _ _ ↦ rfl)).toCatHom
  inv := (CategoryTheory.Functor.mk (fun x ↦ op (OrderDual.ofDual x))
    (fun f ↦ op (homOfLE f.le)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)).toCatHom
  hom_inv_id := by
    apply Cat.Hom.ext
    exact CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)
  inv_hom_id := by
    apply Cat.Hom.ext
    exact CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)

/-- `(nerve P).op` is isomorphic to the nerve of `Pᵒᵈ`. -/
private def nerveOpIsoOrderDual (P : Type) [PartialOrder P] : (nerve P).op ≅ nerve Pᵒᵈ :=
  (nerveOpIso P).symm ≪≫ nerveFunctor.mapIso (opIsoOrderDual P)

set_option backward.isDefEq.respectTransparency false in
/-- In the nerve of any partial order, every constant simplicial object is a groupoid object. -/
private theorem isGroupoidObject_const {P : Type} [PartialOrder P] (a : P) :
    IsGroupoidObject (SSet.const (nerveVertex a) : SimplicialObjectIn (nerve P)) := by
  intro n S T s hST h
  have hdiag : SimplicialObjectRestriction.faceSquareDiagram
      (SSet.const (nerveVertex a) : SimplicialObjectIn (nerve P)) S T s h =
      SSet.const (nerveVertex a) := by
    have h1 : SimplicialObjectRestriction.faceSquareDiagram
        (SSet.const (nerveVertex a) : SimplicialObjectIn (nerve P)) S T s h =
        SimplicialObjectRestriction.faceSquareDiagram (𝟙 (simplexCategoryNerve.{0}).op) S T s h ≫
          SSet.const (nerveVertex a) := by
      rw [← SimplicialObjectRestriction.faceSquareDiagram_comp, Category.id_comp]
    rw [h1, SSet.comp_const]
  rw [hdiag]
  let q : simplicialLeftCone (nerve SimplicialObjectRestriction.FaceCospan.{0}) ⟶ nerve P :=
    SSet.const (nerveVertex a)
  change IsLimitDiagram q
  rw [isLimitDiagram_iff_isColimitDiagram_opposite q]
  have hq' : (oppositeLimitConeDiagram q ≫ (nerveOpIsoOrderDual P).hom :
      simplicialJoin (nerve SimplicialObjectRestriction.FaceCospan.{0}).op (Δ[0] : SSet.{0}) ⟶
        nerve Pᵒᵈ) =
      SSet.const (nerveVertex (OrderDual.toDual a)) := by
    have hop : opFunctor.map q = SSet.const (opObjEquiv.symm (nerveVertex a)) := by
      ext d s; rfl
    have h1 : oppositeLimitConeDiagram q = SSet.const (opObjEquiv.symm (nerveVertex a)) := by
      unfold oppositeLimitConeDiagram
      rw [hop, SSet.comp_const]
    have h2 : oppositeLimitConeDiagram q ≫ (nerveOpIsoOrderDual P).hom =
        SSet.const ((nerveOpIsoOrderDual P).hom.app (op ⦋0⦌)
          (opObjEquiv.symm (nerveVertex a))) := by
      rw [h1, SSet.const_comp]
    refine h2.trans (congrArg SSet.const ?_)
    apply ComposableArrows.ext₀
    change OrderDual.toDual (((nerveOpIso P).inv.app (op ⦋0⦌)
      (opObjEquiv.symm (nerveVertex a))).obj 0).unop = OrderDual.toDual a
    have hobj := nerveOpIso_hom_app_obj P (nerveVertex (op a)) 0
    have hv : (nerveOpIso P).hom.app (op ⦋0⦌) (nerveVertex (op a)) =
        opObjEquiv.symm (nerveVertex a) := by
      apply opObjEquiv.injective
      apply ComposableArrows.ext₀
      exact hobj
    have hinv := congrArg ((nerveOpIso P).inv.app (op ⦋0⦌)) hv.symm
    rw [Iso.hom_inv_id_app_apply] at hinv
    rw [hinv]
    rfl
  let : (nerve P).op.Quasicategory := quasicategory_op
  apply (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso (nerveOpIsoOrderDual P).hom) _).1
  refine hq'.symm ▸ (isColimitDiagram_nerve_iff _).2 ?_
  let K0 : SSet.{0} := (nerve SimplicialObjectRestriction.FaceCospan.{0}).op
  have hrange : Set.range (posetNerveEval
      (simplicialJoinInl K0 (Δ[0] : SSet.{0}) ≫
        SSet.const (nerveVertex (OrderDual.toDual a)))) = {OrderDual.toDual a} := by
    ext y
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, rfl⟩
      dsimp only [posetNerveEval]
      exact nerveEquiv.apply_symm_apply (OrderDual.toDual a)
    · rintro rfl
      refine ⟨opObjEquiv.symm (nerveVertex (AsSmall.up.obj WalkingCospan.one)), ?_⟩
      dsimp only [posetNerveEval]
      exact nerveEquiv.apply_symm_apply y
  have hapex : rightConeApex (SSet.const (nerveVertex (OrderDual.toDual a)) :
      simplicialJoin K0 (Δ[0] : SSet.{0}) ⟶ nerve Pᵒᵈ) = OrderDual.toDual a := by
    dsimp only [rightConeApex]
    exact nerveEquiv.apply_symm_apply (OrderDual.toDual a)
  change IsLUB (Set.range (posetNerveEval
      (simplicialJoinInl K0 (Δ[0] : SSet.{0}) ≫
        SSet.const (nerveVertex (OrderDual.toDual a)))))
    (rightConeApex (SSet.const (nerveVertex (OrderDual.toDual a)) :
      simplicialJoin K0 (Δ[0] : SSet.{0}) ⟶ nerve Pᵒᵈ))
  rw [hrange, hapex]
  exact isLUB_singleton

private theorem yonedaEquiv_degree_const {P : Type} [PartialOrder P] (a : P) :
    SSet.yonedaEquiv
      (SimplicialObjectIn.degree (SSet.const (nerveVertex a) : SimplicialObjectIn (nerve P)) 0) =
    nerveVertex a := by
  rw [SimplicialObjectIn.yonedaEquiv_degree]
  rfl

/-- In the nerve of a partial order, the constant simplicial object at `a` is a group object
exactly when `a` is a top element. -/
private theorem isGroupObject_const_iff {P : Type} [PartialOrder P] (a : P) :
    IsGroupObject (SSet.const (nerveVertex a) : SimplicialObjectIn (nerve P)) ↔
      ∀ b : P, b ≤ a := by
  rw [isGroupObject_iff, yonedaEquiv_degree_const, nerveVertex,
    isFinal_nerve_iff_nonempty_isTerminal]
  constructor
  · rintro ⟨_, ⟨ht⟩⟩ b
    exact (ht.from b).le
  · intro hb
    exact ⟨isGroupoidObject_const a,
      ⟨IsTerminal.ofUniqueHom (fun b ↦ homOfLE (hb b)) (fun _ _ ↦ Subsingleton.elim _ _)⟩⟩

/-- Postcomposing a constant simplicial object with the nerve of a monotone map. -/
private theorem const_comp_nerveMap {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (F : P ⥤ Q) (a : P) :
    (SSet.const (nerveVertex a) : SimplicialObjectIn (nerve P)) ≫ nerveMap F =
      SSet.const (nerveVertex (F.obj a)) := by
  rw [SSet.const_comp]
  congr 1

/-! ### Part 1: the non-constant right adjoint `collapse : Fin 3 → Fin 2` -/

/-- `0 ↦ 0`, `1 ↦ 0`, `2 ↦ 1`. -/
private def collapse : Fin 3 → Fin 2 := ![0, 0, 1]

/-- `0 ↦ 0`, `1 ↦ 2`. -/
private def collapseLeft : Fin 2 → Fin 3 := ![0, 2]

private theorem collapse_gc : GaloisConnection collapseLeft collapse := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide

/-- The functor `Fin 3 ⥤ Fin 2` induced by `collapse`. -/
private def collapseFunctor : Fin 3 ⥤ Fin 2 := collapse_gc.monotone_u.functor

private instance : (collapseFunctor).IsRightAdjoint :=
  ⟨_, ⟨collapse_gc.adjunction⟩⟩

private instance : PreservesFiniteProducts collapseFunctor := inferInstance

/-- `collapse` is not constant. -/
example : collapse 1 ≠ collapse 2 := by decide

/-- The nerve of `collapse` preserves finite product diagrams of ∞-categories. -/
private theorem collapse_preservesFiniteProductDiagrams :
    PreservesFiniteProductDiagrams (nerveMap collapseFunctor) :=
  preservesFiniteProductDiagrams_nerveMap collapseFunctor

/-- **HTT Corollary 7.2.2.5, moving instance.** The group object of `nerve (Fin 3)` concentrated at
`2` is carried by the finite-product-preserving functor `nerve collapse` to a group object of
`nerve (Fin 2)`, now concentrated at the vertex `1`. -/
example :
    IsGroupObject (SSet.const (nerveVertex (2 : Fin 3)) : SimplicialObjectIn (nerve (Fin 3))) ∧
    (SSet.const (nerveVertex (2 : Fin 3)) : SimplicialObjectIn (nerve (Fin 3))) ≫
        nerveMap collapseFunctor = SSet.const (nerveVertex (1 : Fin 2)) ∧
    IsGroupObject ((SSet.const (nerveVertex (2 : Fin 3)) : SimplicialObjectIn (nerve (Fin 3))) ≫
        nerveMap collapseFunctor) := by
  have hU : IsGroupObject
      (SSet.const (nerveVertex (2 : Fin 3)) : SimplicialObjectIn (nerve (Fin 3))) :=
    (isGroupObject_const_iff _).2 fun b ↦ Fin.le_last b
  exact ⟨hU, const_comp_nerveMap collapseFunctor 2,
    hU.comp_of_preservesFiniteProductDiagrams collapse_preservesFiniteProductDiagrams⟩

/-- **HTT Corollary 7.2.2.5 for every group object** of `nerve (Fin 3)`. -/
example (U : SimplicialObjectIn (nerve (Fin 3))) (hU : IsGroupObject U) :
    IsGroupObject (U ≫ nerveMap collapseFunctor) :=
  hU.comp_of_preservesFiniteProductDiagrams collapse_preservesFiniteProductDiagrams

/-- The induced functor `Grp(N(Fin 3)) ⟶ Grp(N(Fin 2))` lifts postcomposition with
`nerve collapse` on simplicial objects. -/
example :
    groupObjectsMapOfPreservesFiniteProducts (nerveMap collapseFunctor)
        collapse_preservesFiniteProductDiagrams ≫ (groupObjects (nerve (Fin 2))).ι =
      (groupObjects (nerve (Fin 3))).ι ≫
        (ihom (simplexCategoryNerve.{0}).op).map (nerveMap collapseFunctor) :=
  groupObjectsMapOfPreservesFiniteProducts_ι _ _

/-! ### Part 2: negative control, the inclusion `Fin 2 ↪ Fin 3` -/

private def inclFunctor : Fin 2 ⥤ Fin 3 := Fin.strictMono_castSucc.monotone.functor

/-- The inclusion `Fin 2 ↪ Fin 3` does not preserve final objects, and it carries the group object
of `nerve (Fin 2)` concentrated at `1` to a simplicial object of `nerve (Fin 3)` which is a groupoid
object but not a group object. -/
example :
    ¬ PreservesFinalObjects (nerveMap inclFunctor) ∧
    IsGroupObject (SSet.const (nerveVertex (1 : Fin 2)) : SimplicialObjectIn (nerve (Fin 2))) ∧
    IsGroupoidObject ((SSet.const (nerveVertex (1 : Fin 2)) : SimplicialObjectIn (nerve (Fin 2))) ≫
      nerveMap inclFunctor) ∧
    ¬ IsGroupObject ((SSet.const (nerveVertex (1 : Fin 2)) : SimplicialObjectIn (nerve (Fin 2))) ≫
      nerveMap inclFunctor) := by
  have hU : IsGroupObject
      (SSet.const (nerveVertex (1 : Fin 2)) : SimplicialObjectIn (nerve (Fin 2))) :=
    (isGroupObject_const_iff _).2 fun b ↦ Fin.le_last b
  have hImg : ¬ IsGroupObject
      ((SSet.const (nerveVertex (1 : Fin 2)) : SimplicialObjectIn (nerve (Fin 2))) ≫
        nerveMap inclFunctor) := by
    rw [const_comp_nerveMap, isGroupObject_const_iff]
    intro h
    exact absurd (h 2) (by decide)
  refine ⟨fun hPres ↦ ?_, hU, ?_, hImg⟩
  · have h1 : IsFinal (nerve (Fin 2)) (nerveEquiv.symm (1 : Fin 2)) :=
      (isFinal_nerve_iff_nonempty_isTerminal (1 : Fin 2)).2
        ⟨IsTerminal.ofUniqueHom (fun b ↦ homOfLE (Fin.le_last b)) (fun _ _ ↦ Subsingleton.elim _ _)⟩
    have h2 := hPres _ h1
    change IsFinal (nerve (Fin 3)) (nerveEquiv.symm (inclFunctor.obj 1)) at h2
    obtain ⟨ht⟩ := (isFinal_nerve_iff_nonempty_isTerminal _).1 h2
    exact absurd (ht.from (2 : Fin 3)).le (by decide)
  · rw [const_comp_nerveMap]
    exact isGroupoidObject_const _

end

end HigherToposTheory.Examples.GroupObjectFiniteProducts
