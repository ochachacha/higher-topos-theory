module

public import HigherToposTheory.Chapter2.LocallyCartesianCriterion
public import LeanFormalizations.Quasicategories.KanReplacement
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import LeanFormalizations.Quasicategories.RightMappingSpacePullbacks

import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.KanHomotopyInverse
import LeanFormalizations.Quasicategories.MappingSpacesKan
import LeanFormalizations.Quasicategories.RightEdgeConeFibrations
import LeanFormalizations.Quasicategories.RightMappingSpaceStdSimplex
import all LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
import all LeanFormalizations.Quasicategories.RightMappingSpacePullbacks

/-!
# The Cartesian edge criterion over the interval

[HTT Lemma 5.2.2.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=362)
(April 9, 2017, printed p. 344, PDF p. 362) specializes Proposition 2.4.4.3
to the walking arrow. For a vertex over zero, both base
cone fibers in the mapping-space square are terminal. For a vertex over one,
the strict Cartesian comparison is between empty simplicial sets. The
source restriction of the edge cone is a trivial Kan fibration, so the
remaining condition is invertibility of actual postcomposition in the
homotopy category of spaces.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

private theorem simplicialOvercategoryFiberRestrict_comp_isoShared {A B C : SSet.{u}}
    {f : B ⟶ C} {g : A ⟶ C} (k : A ⟶ B) (hk : k ≫ f = g) (x : C _⦋0⦌) :
    simplicialOvercategoryFiberRestrict k rfl (SSet.const x) ≫
        ((simplicialOvercategoryFiberCongr hk rfl) ≪≫
          simplicialOvercategoryPullbackIsoShared g (SSet.const x)).hom =
      (simplicialOvercategoryPullbackIsoShared f (SSet.const x)).hom ≫
        coneFiberRestrictTo k hk x := by
  subst g
  simp only [Iso.trans_hom, simplicialOvercategoryFiberCongr, eqToIso.hom, eqToHom_refl,
    Category.id_comp]
  apply pullback.hom_ext
  · simp only [Category.assoc, simplicialOvercategoryPullbackIsoShared_hom_fst,
      simplicialOvercategoryFiberRestrict_fst_assoc, coneFiberRestrictTo_fst]
    rw [← Category.assoc _ _ (leftJoinExtensionsRestrictTo k rfl),
      simplicialOvercategoryPullbackIsoShared_hom_fst,
      Category.assoc, simplicialOvercategoryRestrict_isoShared]
    simp only [leftJoinExtensionsRestrictTo, eqToHom_refl, Category.comp_id]
  · simp only [Category.assoc, simplicialOvercategoryPullbackIsoShared_hom_snd,
      simplicialOvercategoryFiberRestrict_snd, coneFiberRestrictTo_snd]

private theorem trivialKanFibrations_cartesianEdgeFiberSquareTop_iff_postcompose
    {X : SSet.{u}} [X.Quasicategory] (x : X _⦋0⦌) {y z : X _⦋0⦌} (e : SSet.Edge y z) :
    trivialKanFibrations (cartesianEdgeFiberSquareTop (SSet.yonedaEquiv.symm e.edge)
      (SSet.const x)) ↔ IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose x e)) := by
  let f : (Δ[1] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm e.edge
  have hz : stdSimplex.δ (0 : Fin 2) ≫ f = SSet.const z :=
    e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero z)
  let a := simplicialOvercategoryPullbackIsoShared f (SSet.const x : Δ[0] ⟶ X)
  let b := simplicialOvercategoryPullbackIsoShared (SSet.const z : Δ[0] ⟶ X)
    (SSet.const x : Δ[0] ⟶ X)
  let c := (simplicialOvercategoryFiberCongr hz rfl) ≪≫ b
  have hcomm : cartesianEdgeFiberSquareTop f (SSet.const x) ≫ c.hom =
      a.hom ≫ rightMappingSpaceOverEdgeToTarget x e := by
    rw [rightMappingSpaceOverEdgeToTarget_eq_coneFiberRestrictTo]
    exact simplicialOvercategoryFiberRestrict_comp_isoShared (f := f)
      (stdSimplex.δ (0 : Fin 2)) hz x
  let arrowIso := Arrow.isoMk' (cartesianEdgeFiberSquareTop f (SSet.const x))
    (rightMappingSpaceOverEdgeToTarget x e) a c hcomm.symm
  rw [trivialKanFibrations.arrow_mk_iso_iff arrowIso]
  have := fibration_rightMappingSpaceOverEdgeToTarget x e
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x z
  have : (rightMappingSpaceOverEdge x e).KanComplex :=
    isFibrant_of_fibration (rightMappingSpaceOverEdgeToTarget x e)
  have htarget : trivialKanFibrations (rightMappingSpaceOverEdgeToTarget x e) ↔
      IsIso (toKanHomotopyCategory.map (rightMappingSpaceOverEdgeToTarget x e)) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms, isIso_toKanHomotopyCategory_map_iff_of_kan]
    refine ⟨hasSimplicialHomotopyInverse_of_rlp_monomorphisms _, ?_⟩
    rintro ⟨s, ⟨H⟩, ⟨H'⟩⟩
    exact rlp_monomorphisms_of_fibration_of_homotopyInverse _ s H H'
  rw [htarget, rightMappingSpacePostcompose, Functor.map_comp]
  let K := toKanHomotopyCategory.{u}
  have hS : IsIso (K.map (rightMappingSpaceOverEdgeToSource x e)) :=
    isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
      (categoricalEquivalence_of_rlp_monomorphisms (rlp_rightMappingSpaceOverEdgeToSource x e))
  have hsec : IsIso (K.map (rightMappingSpaceOverEdgeSection x e)) := by
    rw [← isIso_comp_right_iff _ (K.map (rightMappingSpaceOverEdgeToSource x e)),
      ← Functor.map_comp, rightMappingSpaceOverEdgeSection_comp, K.map_id]
    infer_instance
  exact (isIso_comp_left_iff _ _).symm

private theorem trivialKanFibrations_cartesianEdgeFiberComparison_of_over_one {X : SSet.{u}}
    (p : X ⟶ Δ[1]) (f : (Δ[1] : SSet.{u}) ⟶ X) (hf : f ≫ p = 𝟙 _)
    (x : (Δ[0] : SSet.{u}) ⟶ X) (hx : yonedaEquiv (x ≫ p) 0 = 1) :
    trivialKanFibrations (cartesianEdgeFiberComparison p f x) := by
  have hE := isEmpty_simplicialOvercategoryFiber_stdSimplex (f ≫ p) (x ≫ p)
    (by rw [hf, hx]; decide)
  let a := cartesianEdgeFiberSquareLeft p f x
  let b := cartesianEdgeFiberPullbackComparison p f x ≫ pullback.snd _ _
  have emptyAt {A : SSet.{u}} (g : A ⟶ simplicialOvercategoryFiber (f ≫ p) (x ≫ p))
      (d : SimplexCategoryᵒᵖ) : IsEmpty (A.obj d) :=
    ⟨fun t ↦ hE.false ((simplicialOvercategoryFiber (f ≫ p) (x ≫ p)).map
      (SimplexCategory.const ⦋0⦌ d.unop 0).op (g.app d t))⟩
  have : ∀ d, IsIso ((cartesianEdgeFiberComparison p f x).app d) := fun d ↦
    (isIso_iff_bijective _).2 ⟨fun t _ _ ↦ (emptyAt a d).elim t, fun t ↦ (emptyAt b d).elim t⟩
  have := NatIso.isIso_of_isIso_app (cartesianEdgeFiberComparison p f x)
  exact trivialKanFibrations.of_isIso _

/-- HTT Lemma 5.2.2.10 in ambient right mapping spaces. An edge over the forward
edge is Cartesian exactly when its actual postcomposition is invertible in the
Kan homotopy category for all vertices over zero. -/
theorem isPCartesianEdge_iff_isIso_rightMappingSpacePostcompose {X : SSet.{u}}
    (p : X ⟶ Δ[1]) [SSet.InnerFibration p] {y z : X _⦋0⦌} (e : SSet.Edge y z)
    (he : SSet.yonedaEquiv.symm e.edge ≫ p = 𝟙 _) :
    letI : X.Quasicategory := SSet.quasicategory_of_innerFibration p
    IsPCartesianEdge p (SSet.yonedaEquiv.symm e.edge) ↔
      ∀ (x : X _⦋0⦌), p.app (op ⦋0⦌) x = stdSimplex.obj₀Equiv.symm 0 →
        IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose x e)) := by
  let : X.Quasicategory := SSet.quasicategory_of_innerFibration p
  let f : (Δ[1] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm e.edge
  have pointwise (x : X _⦋0⦌) (hx : p.app (op ⦋0⦌) x = stdSimplex.obj₀Equiv.symm 0) :
      trivialKanFibrations (cartesianEdgeFiberComparison p f (SSet.const x)) ↔
        IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose x e)) := by
    have hx₀ : SSet.yonedaEquiv ((SSet.const x : Δ[0] ⟶ X) ≫ p) 0 = 0 := by
      rw [SSet.const_comp, SSet.yonedaEquiv_const, hx]
      rfl
    let bottomSource := isTerminalSimplicialOvercategoryFiberStdSimplex (f ≫ p)
      (SSet.const x ≫ p) (by rw [hx₀]; exact Fin.zero_le _)
    let bottomTarget := isTerminalSimplicialOvercategoryFiberStdSimplex
      (stdSimplex.δ (0 : Fin 2) ≫ f ≫ p) (SSet.const x ≫ p)
      (by rw [hx₀]; exact Fin.zero_le _)
    have := isIso_of_isTerminal bottomSource bottomTarget
      (cartesianEdgeFiberSquareBottom p f (SSet.const x))
    exact (trivialKanFibrations_cartesianEdgeFiberSquareTop_iff p f (SSet.const x)).symm.trans
      (trivialKanFibrations_cartesianEdgeFiberSquareTop_iff_postcompose x e)
  refine ⟨fun h x hx ↦ (pointwise x hx).1 (trivialKanFibrations_cartesianEdgeFiberComparison h _),
    fun h ↦ ?_⟩
  apply (isPCartesianEdge_iff_hasSimplicialHomotopyInverse_cartesianEdgeFiberComparison p f).2
  intro a
  have ht : trivialKanFibrations (cartesianEdgeFiberComparison p f a) := by
    let x := SSet.yonedaEquiv a
    have ha : a = SSet.const x := by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    have hx : stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) x) = 0 ∨
        stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) x) = 1 := by
      generalize stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) x) = i
      fin_cases i <;> simp
    rcases hx with hx | hx
    · have hx₀ : p.app (op ⦋0⦌) x = stdSimplex.obj₀Equiv.symm 0 :=
        stdSimplex.obj₀Equiv.injective (by simpa only [Equiv.apply_symm_apply] using hx)
      rw [ha]
      exact (pointwise x hx₀).2 (h x hx₀)
    · apply trivialKanFibrations_cartesianEdgeFiberComparison_of_over_one p f he a
      rw [ha, SSet.const_comp, SSet.yonedaEquiv_const]
      exact hx
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at ht
  exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ ht

private theorem intervalVertexFiber_image {X : SSet.{u}} (p : X ⟶ Δ[1])
    (b : (Δ[1] : SSet.{u}) _⦋0⦌)
    (v : (pullback p (SSet.const b : Δ[0] ⟶ Δ[1])) _⦋0⦌) :
    p.app (op ⦋0⦌) ((pullback.fst p (SSet.const b : Δ[0] ⟶ Δ[1])).app _ v) = b := by
  change ((pullback.fst p (SSet.const b : Δ[0] ⟶ Δ[1]) ≫ p).app _ v) = b
  rw [pullback.condition, SSet.comp_const, SSet.const_app]
  rw [SimplexCategory.const_eq_id, op_id]
  change ((Δ[1] : SSet.{u}).map (𝟙 (op ⦋0⦌))) b = b
  simp

/-- Inclusion of either strict vertex fiber of a simplicial set over the interval
is an isomorphism on right mapping simplicial sets. -/
theorem isIso_rightMappingSpaceMap_intervalVertexFiber {X : SSet.{u}} (p : X ⟶ Δ[1])
    (b : (Δ[1] : SSet.{u}) _⦋0⦌) (x y : (pullback p (SSet.const b : Δ[0] ⟶ Δ[1])) _⦋0⦌) :
    IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap
      (pullback.fst p (SSet.const b : Δ[0] ⟶ Δ[1])) x y) := by
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const b
  let i := pullback.fst p v
  let j := pullback.snd p v
  have hs (t : (pullback p v) _⦋0⦌) : j.app (op ⦋0⦌) t = stdSimplex.obj₀Equiv.symm 0 :=
    stdSimplex.obj₀Equiv.injective (by rw [Equiv.apply_symm_apply]; exact Fin.fin_one_eq_zero _)
  let ht : IsTerminal (LeanFormalizations.Quasicategories.rightMappingSpace
      (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y)) := by
    rw [hs x, hs y]
    exact isTerminal_rightMappingSpace_stdSimplex (le_refl (0 : Fin 1))
  let hb : IsTerminal (LeanFormalizations.Quasicategories.rightMappingSpace
      (p.app (op ⦋0⦌) (i.app (op ⦋0⦌) x)) (p.app (op ⦋0⦌) (i.app (op ⦋0⦌) y))) := by
    change IsTerminal (LeanFormalizations.Quasicategories.rightMappingSpace
      (p.app (op ⦋0⦌) ((pullback.fst p v).app _ x))
      (p.app (op ⦋0⦌) ((pullback.fst p v).app _ y)))
    rw [intervalVertexFiber_image p b x, intervalVertexFiber_image p b y,
      ← stdSimplex.obj₀Equiv.symm_apply_apply b]
    exact isTerminal_rightMappingSpace_stdSimplex (le_refl _)
  exact (isPullback_rightMappingSpaceMap (IsPullback.of_hasPullback p v) x y).isIso_fst_of_isIso
    (isIso_of_isTerminal ht hb _)

/-- The source of a forward edge over the interval lies over vertex zero. -/
theorem intervalForwardEdge_source_image {X : SSet.{u}} (p : X ⟶ Δ[1])
    {y z : X _⦋0⦌} (e : SSet.Edge y z) (he : SSet.yonedaEquiv.symm e.edge ≫ p = 𝟙 _) :
    p.app (op ⦋0⦌) y = stdSimplex.obj₀Equiv.symm 0 := by
  have h := congrArg (stdSimplex.δ (1 : Fin 2) ≫ ·) he
  rw [← Category.assoc, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
    SSet.const_comp, Category.comp_id, stdSimplex.δ_one_eq_const] at h
  simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h

/-- HTT Lemma 5.2.2.10 with the source mapping space in the actual strict zero
fiber. The map includes this mapping space into the total simplicial set and
then postcomposes with the given edge. -/
theorem isPCartesianEdge_iff_isIso_rightMappingSpacePostcompose_strictSourceFiber {X : SSet.{u}}
    (p : X ⟶ Δ[1]) [SSet.InnerFibration p] {y z : X _⦋0⦌} (e : SSet.Edge y z)
    (he : SSet.yonedaEquiv.symm e.edge ≫ p = 𝟙 _) :
    letI : X.Quasicategory := SSet.quasicategory_of_innerFibration p
    let v : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
    let i := pullback.fst p v
    let hy := intervalForwardEdge_source_image p e he
    IsPCartesianEdge p (SSet.yonedaEquiv.symm e.edge) ↔
      ∀ x : (pullback p v) _⦋0⦌,
        IsIso (toKanHomotopyCategory.map
          (rightMappingSpaceMapTo i x (strictFiberVertex p y hy) rfl
            (strictFiberVertex_fst p y hy) ≫ rightMappingSpacePostcompose (i.app (op ⦋0⦌) x) e)) := by
  dsimp only
  let : X.Quasicategory := SSet.quasicategory_of_innerFibration p
  let b : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let i := pullback.fst p (SSet.const b : Δ[0] ⟶ Δ[1])
  let hy := intervalForwardEdge_source_image p e he
  let mapIn (x : (pullback p (SSet.const b : Δ[0] ⟶ Δ[1])) _⦋0⦌) :=
    rightMappingSpaceMapTo i x (strictFiberVertex p y hy) rfl (strictFiberVertex_fst p y hy)
  have hIso (x : (pullback p (SSet.const b : Δ[0] ⟶ Δ[1])) _⦋0⦌) :
      IsIso (toKanHomotopyCategory.map (mapIn x)) := by
    have := isIso_rightMappingSpaceMap_intervalVertexFiber p b x (strictFiberVertex p y hy)
    have : IsIso (mapIn x) := by
      unfold mapIn rightMappingSpaceMapTo
      infer_instance
    infer_instance
  refine (isPCartesianEdge_iff_isIso_rightMappingSpacePostcompose p e he).trans ?_
  change (∀ (x : X _⦋0⦌), p.app (op ⦋0⦌) x = b → IsIso
    (toKanHomotopyCategory.map (rightMappingSpacePostcompose x e))) ↔
      ∀ x, IsIso (toKanHomotopyCategory.map
        (mapIn x ≫ rightMappingSpacePostcompose (i.app (op ⦋0⦌) x) e))
  constructor
  · intro h x
    rw [Functor.map_comp, isIso_comp_left_iff]
    exact h _ (intervalVertexFiber_image p b x)
  · intro h x hx
    have h' := h (strictFiberVertex p x hx)
    rw [Functor.map_comp, isIso_comp_left_iff] at h'
    have hx' : i.app (op ⦋0⦌) (strictFiberVertex p x hx) = x := strictFiberVertex_fst p x hx
    rwa [hx'] at h'

end

end HigherToposTheory
