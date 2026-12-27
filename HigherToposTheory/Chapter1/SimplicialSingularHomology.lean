module

public import HigherToposTheory.Chapter1.SingularWeakEquivalences
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Topology.Homotopy.Contractible

import HigherToposTheory.Chapter1.SingularKanComplex
import HigherToposTheory.Chapter5.SimplicialCoveringHomology
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels

/-!
# Simplicial-to-singular homology comparisons

Specializing the covering homology invariance theorem (`simplicialCover.quasiIso_chainComplexMap_of_geometric`)
to the trivial group yields a natural isomorphism between simplicial homology of a small simplicial
set `K` and singular homology of its geometric realization `|K|`, with coefficients in any small
abelian group `R`.

We also package the elementary singular homotopy-invariance consequences, simplicial pushout
excision on relative chain complexes (via Mathlib's `isIso_cokernel_map_of_isPushout`), and
naturality of the canonical degree-0 augmentation `SSet.homology₀ε`.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology SSet Opposite
open scoped Simplicial

namespace HigherToposTheory

noncomputable section

private abbrev singularH (R : AddCommGrpCat.{0}) (n : ℕ) : TopCat.{0} ⥤ AddCommGrpCat.{0} :=
  (singularHomologyFunctor AddCommGrpCat.{0} n).obj R

/-- Constant classifying map into `BG PUnit.{1}`. -/
private def trivialBGMap (S : SSet.{0}) : S ⟶ BG PUnit.{1} :=
  { app := fun _ => TypeCat.ofHom fun _ =>
      { obj := fun _ => SingleObj.star PUnit.{1}
        map := fun _ => PUnit.unit
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    naturality := fun _ _ _ => by
      ext _
      exact ComposableArrows.ext (fun _ => rfl) (fun _ _ => rfl) }

/-- The trivial-group simplicial cover of `S` is canonically isomorphic to `S`. -/
private def trivialCoverIso {S : SSet.{0}} (α : S ⟶ BG PUnit.{1}) :
    simplicialCover α ≅ S where
  hom :=
    { app := fun _ => TypeCat.ofHom Prod.fst
      naturality := fun _ _ _ => by ext p; rfl }
  inv :=
    { app := fun _ => TypeCat.ofHom fun s => (s, PUnit.unit)
      naturality := fun _ _ _ => by
        ext s
        exact Prod.ext rfl rfl }
  hom_inv_id := by
    ext _ p
    exact Prod.ext rfl rfl
  inv_hom_id := by
    ext _ s
    rfl

/-- Every simplicial geometric weak equivalence into a Kan complex induces a quasi-isomorphism
on simplicial chain complexes with coefficients in any small abelian group `R`. -/
theorem quasiIso_chainComplexMap_of_geometricWeakEquivalence (R : AddCommGrpCat.{0})
    {K X : SSet.{0}} [X.KanComplex] {f : K ⟶ X}
    (hf : simplicialGeometricWeakEquivalences f) :
    QuasiIso (SSet.chainComplexMap f R) := by
  have : QuasiIso (SSet.chainComplexMap
      (simplicialCover.map f (trivialBGMap X)) R) :=
    simplicialCover.quasiIso_chainComplexMap_of_geometric R hf (trivialBGMap X)
  let eK := trivialCoverIso (f ≫ trivialBGMap X)
  let eX := trivialCoverIso (trivialBGMap X)
  have hnat : SSet.chainComplexMap (simplicialCover.map f (trivialBGMap X)) R ≫
        SSet.chainComplexMap eX.hom R =
      SSet.chainComplexMap eK.hom R ≫ SSet.chainComplexMap f R := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    rfl
  have : IsIso (SSet.chainComplexMap eK.hom R) :=
    ((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj R).map_isIso eK.hom
  have : IsIso (SSet.chainComplexMap eX.hom R) :=
    ((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj R).map_isIso eX.hom
  have : QuasiIso (SSet.chainComplexMap eK.hom R ≫ SSet.chainComplexMap f R) := by
    rw [← hnat]
    exact quasiIso_comp (SSet.chainComplexMap (simplicialCover.map f (trivialBGMap X)) R)
      (SSet.chainComplexMap eX.hom R)
  exact quasiIso_of_comp_left (SSet.chainComplexMap eK.hom R) (SSet.chainComplexMap f R)

/-- The realization-singular unit `K ⟶ Sing |K|` induces a quasi-isomorphism on simplicial
chain complexes with coefficients in any small abelian group `R`. -/
instance quasiIso_chainComplexMap_unit (K : SSet.{0}) (R : AddCommGrpCat.{0}) :
    QuasiIso (SSet.chainComplexMap (sSetTopAdj.unit.app K) R) := by
  have : ((SSet.toTop ⋙ TopCat.toSSet).obj K).KanComplex := singularSet_kanComplex |K|
  exact quasiIso_chainComplexMap_of_geometricWeakEquivalence R
    (simplicialGeometricWeakEquivalences_unit K)

/-- Natural isomorphism between simplicial homology of `K` and singular homology of `|K|`,
induced by the realization-singular adjunction unit `sSetTopAdj.unit.app K`. -/
def sSetToSingularIso (K : SSet.{0}) (R : AddCommGrpCat.{0}) (n : ℕ) :
    K.homology R n ≅ ((singularHomologyFunctor AddCommGrpCat.{0} n).obj R).obj |K| := by
  have hIso : IsIso (SSet.homologyMap (sSetTopAdj.unit.app K) R n) := by
    change IsIso (HomologicalComplex.homologyMap
      (SSet.chainComplexMap (sSetTopAdj.unit.app K) R) n)
    rw [← quasiIsoAt_iff_isIso_homologyMap]
    infer_instance
  exact @asIso _ _ _ _ (SSet.homologyMap (sSetTopAdj.unit.app K) R n) hIso

theorem sSetToSingularIso_hom (K : SSet.{0}) (R : AddCommGrpCat.{0}) (n : ℕ) :
    (sSetToSingularIso K R n).hom = SSet.homologyMap (sSetTopAdj.unit.app K) R n := by
  unfold sSetToSingularIso
  rfl

@[reassoc]
theorem sSetToSingularIso_naturality {K L : SSet.{0}} (f : K ⟶ L)
    (R : AddCommGrpCat.{0}) (n : ℕ) :
    SSet.homologyMap f R n ≫ (sSetToSingularIso L R n).hom =
      (sSetToSingularIso K R n).hom ≫
        ((singularHomologyFunctor AddCommGrpCat.{0} n).obj R).map (SSet.toTop.map f) := by
  change SSet.homologyMap f R n ≫ SSet.homologyMap (sSetTopAdj.unit.app L) R n =
    SSet.homologyMap (sSetTopAdj.unit.app K) R n ≫
      SSet.homologyMap (TopCat.toSSet.map (SSet.toTop.map f)) R n
  rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp]
  congr 1
  exact sSetTopAdj.unit.naturality f

/-- Homotopic maps induce the same morphism on singular homology. -/
theorem singularHomology_map_eq_of_homotopic {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (h : f.hom.Homotopic g.hom) (R : AddCommGrpCat.{0}) (n : ℕ) :
    ((singularHomologyFunctor AddCommGrpCat.{0} n).obj R).map f =
      ((singularHomologyFunctor AddCommGrpCat.{0} n).obj R).map g := by
  obtain ⟨H'⟩ := h
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor H' R n

/-- Positive-degree singular homology of a contractible space vanishes. -/
theorem isZero_singularHomology_of_contractible (X : TopCat.{0}) [ContractibleSpace X]
    (R : AddCommGrpCat.{0}) {n : ℕ} (hn : n ≠ 0) :
    IsZero (((singularHomologyFunctor AddCommGrpCat.{0} n).obj R).obj X) := by
  obtain ⟨x, ⟨h⟩⟩ := id_nullhomotopic X
  let pt : TopCat.{0} := TopCat.of PUnit
  let p : X ⟶ pt := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let s : pt ⟶ X := TopCat.ofHom (ContinuousMap.const pt x)
  have hpt : IsZero ((singularH R n).obj pt) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace AddCommGrpCat.{0} n R pt hn
  have hid : (singularH R n).map (p ≫ s) = 𝟙 _ := by
    rw [← (singularH R n).map_id]
    exact singularHomology_map_eq_of_homotopic ⟨h.symm⟩ R n
  rw [IsZero.iff_id_eq_zero, ← hid, (singularH R n).map_comp,
    hpt.eq_of_src ((singularH R n).map s) 0, comp_zero]

/-- Any constant map induces the zero morphism in positive-degree singular homology. -/
theorem singularHomology_map_const_eq_zero (X Y : TopCat.{0}) (y : Y)
    (R : AddCommGrpCat.{0}) {n : ℕ} (hn : n ≠ 0) :
    ((singularHomologyFunctor AddCommGrpCat.{0} n).obj R).map
      (TopCat.ofHom (ContinuousMap.const X y)) = 0 := by
  let pt : TopCat.{0} := TopCat.of PUnit
  let p : X ⟶ pt := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let s : pt ⟶ Y := TopCat.ofHom (ContinuousMap.const pt y)
  have hfac : TopCat.ofHom (ContinuousMap.const X y) = p ≫ s := rfl
  have hpt : IsZero ((singularH R n).obj pt) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace AddCommGrpCat.{0} n R pt hn
  rw [hfac, (singularH R n).map_comp, hpt.eq_of_src ((singularH R n).map s) 0, comp_zero]

/-- If the geometric realization `|K|` is contractible, then positive-degree simplicial homology
of `K` vanishes. -/
theorem isZero_sSet_homology_of_contractible_realization (K : SSet.{0})
    (hK : ContractibleSpace |K|) (R : AddCommGrpCat.{0}) {n : ℕ} (hn : n ≠ 0) :
    IsZero (K.homology R n) :=
  (@isZero_singularHomology_of_contractible |K| hK R n hn).of_iso (sSetToSingularIso K R n)

/-- Simplicial pushout excision: a pushout square of simplicial sets along a monomorphism induces
an isomorphism on relative simplicial chain complexes. -/
theorem isIso_sSetPair_chainComplexMap_of_isPushout
    {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{w} C] (R : C)
    {A A' B B' : SSet.{w}} {f : A ⟶ A'} {g : A ⟶ B} {f' : B ⟶ B'} {g' : A' ⟶ B'}
    (sq : IsPushout g f f' g') [Mono f] [Mono f'] :
    IsIso (SSetPair.chainComplexMap (P := SSetPair.of f) (P' := SSetPair.of f')
      (SSetPair.homMk g g' sq.w) R) := by
  have : PreservesColimitsOfShape WalkingSpan ((SSet.chainComplexFunctor C).obj R) :=
    HomologicalComplex.preservesColimitsOfShape_of_eval _ fun n => by
      have : PreservesColimitsOfShape WalkingSpan (sigmaConst.obj R) :=
        PreservesColimitsOfSize.preservesColimitsOfShape
      exact preservesColimitsOfShape_of_natIso
        (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
          simp [SSet.chainComplexFunctor, SimplicialObject.whiskering]) :
          ((evaluation _ _).obj (op ⦋n⦌) ⋙ sigmaConst.obj R) ≅
            ((SSet.chainComplexFunctor C).obj R ⋙ HomologicalComplex.eval _ _ n))
  let P := SSetPair.of f
  let P' := SSetPair.of f'
  let φP : P ⟶ P' := SSetPair.homMk g g' sq.w
  have hPush : IsPushout (SSet.chainComplexMap P.hom R) (SSet.chainComplexMap φP.left R)
      (SSet.chainComplexMap φP.right R) (SSet.chainComplexMap P'.hom R) :=
    (sq.map ((SSet.chainComplexFunctor C).obj R)).flip
  have : IsIso (cokernel.map _ _ _ _ hPush.w) := isIso_cokernel_map_of_isPushout hPush
  let e : P.chainComplex R ≅ cokernel (SSet.chainComplexMap P.hom R) :=
    (P.isColimitCokernelCoforkChainComplex R).coconePointUniqueUpToIso (colimit.isColimit _)
  let e' : P'.chainComplex R ≅ cokernel (SSet.chainComplexMap P'.hom R) :=
    (P'.isColimitCokernelCoforkChainComplex R).coconePointUniqueUpToIso (colimit.isColimit _)
  have he : P.chainComplexπ R ≫ e.hom = cokernel.π (SSet.chainComplexMap P.hom R) :=
    (P.isColimitCokernelCoforkChainComplex R).comp_coconePointUniqueUpToIso_hom
      (colimit.isColimit _) WalkingParallelPair.one
  have he' : P'.chainComplexπ R ≫ e'.hom = cokernel.π (SSet.chainComplexMap P'.hom R) :=
    (P'.isColimitCokernelCoforkChainComplex R).comp_coconePointUniqueUpToIso_hom
      (colimit.isColimit _) WalkingParallelPair.one
  have hnat : P.chainComplexπ R ≫ SSetPair.chainComplexMap φP R =
      SSet.chainComplexMap φP.right R ≫ P'.chainComplexπ R :=
    (((SSetPair.chainComplexFunctorπ C).app R).naturality φP).symm
  have hcomm : SSetPair.chainComplexMap φP R ≫ e'.hom = e.hom ≫ cokernel.map _ _ _ _ hPush.w := by
    apply (cancel_epi (P.chainComplexπ R)).1
    rw [← Category.assoc, hnat, Category.assoc, he', ← Category.assoc, he, cokernel.π_desc]
  have hfac : SSetPair.chainComplexMap φP R = e.hom ≫ cokernel.map _ _ _ _ hPush.w ≫ e'.inv := by
    rw [← Category.assoc, ← hcomm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hfac]
  infer_instance

/-- Naturality of the canonical degree-0 augmentation `SSet.homology₀ε` with respect to every
simplicial map. -/
theorem sSet_homologyMap_comp_homology₀ε
    {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{w} C] [CategoryWithHomology C]
    {X Y : SSet.{w}} (f : X ⟶ Y) (R : C) :
    SSet.homologyMap f R 0 ≫ Y.homology₀ε R = X.homology₀ε R := by
  have hiX : IsIso ((X.chainComplex R).iCycles 0) :=
    HomologicalComplex.isIso_iCycles _ 0 0 (by simp) (by simp)
  apply (cancel_epi ((X.chainComplex R).homologyπ 0)).1
  apply (cancel_epi (inv ((X.chainComplex R).iCycles 0))).1
  apply SSet.chainComplex_hom_ext
  intro x
  have hlift : X.ιChainComplex x ≫ inv ((X.chainComplex R).iCycles 0) =
      (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) := by
    apply (cancel_mono ((X.chainComplex R).iCycles 0)).1
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, HomologicalComplex.liftCycles_i]
  have hcyc : (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) ≫
      HomologicalComplex.cyclesMap (SSet.chainComplexMap f R) 0 =
      (Y.chainComplex R).liftCycles (Y.ιChainComplex (f.app _ x)) 0 (by simp) (by simp) := by
    apply (cancel_mono ((Y.chainComplex R).iCycles 0)).1
    rw [Category.assoc, HomologicalComplex.cyclesMap_i, HomologicalComplex.liftCycles_i_assoc,
      HomologicalComplex.liftCycles_i, SSet.ι_chainComplexMap_f]
  calc X.ιChainComplex x ≫ inv ((X.chainComplex R).iCycles 0) ≫ (X.chainComplex R).homologyπ 0 ≫
          SSet.homologyMap f R 0 ≫ Y.homology₀ε R
      = (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) ≫
          (X.chainComplex R).homologyπ 0 ≫
            HomologicalComplex.homologyMap (SSet.chainComplexMap f R) 0 ≫ Y.homology₀ε R := by
        rw [← Category.assoc, hlift]
    _ = ((X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) ≫
          HomologicalComplex.cyclesMap (SSet.chainComplexMap f R) 0) ≫
            (Y.chainComplex R).homologyπ 0 ≫ Y.homology₀ε R := by
        rw [HomologicalComplex.homologyπ_naturality_assoc, Category.assoc]
    _ = 𝟙 R := by
        rw [hcyc, SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε]
    _ = X.ιChainComplex x ≫ inv ((X.chainComplex R).iCycles 0) ≫
          (X.chainComplex R).homologyπ 0 ≫ X.homology₀ε R := by
        rw [← Category.assoc, hlift, SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε]

end

end HigherToposTheory
