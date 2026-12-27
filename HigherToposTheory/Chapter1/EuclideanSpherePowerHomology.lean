module

public import HigherToposTheory.Chapter1.EuclideanSpherePower
public import HigherToposTheory.Chapter1.SimplicialSingularHomology

import HigherToposTheory.Chapter1.SingularSphereComparison
import all HigherToposTheory.Chapter1.EuclideanSpherePower
import all HigherToposTheory.Chapter1.WeakHomotopySphere
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Singular homology of the Euclidean two-sphere and its power maps

We compute the singular homology of `EuclideanSphere 2` with coefficients in any small abelian
group `R : AddCommGrpCat.{0}` (`H₀ ≅ R`, `H₂ ≅ R`, and `H_m = 0` for `m ∉ {0, 2}`) via the
simplicial boundary `∂Δ[3]` and `sSetToSingularIso`.

Using simplicial pushout excision on the wedge `∂Δ[3] ∨ ∂Δ[3]` and the cubical pinch defining
`SpherePower.powerMap o k`, we show that `SpherePower.powerMap o k` acts on singular homology
as multiplication by `k` in every positive degree `m ≠ 0` and as the identity in degree `0`.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology SSet Opposite
open scoped Simplicial Topology Topology.Homotopy unitInterval

namespace HigherToposTheory

noncomputable section

private abbrev H (R : AddCommGrpCat.{0}) (n : ℕ) : TopCat.{0} ⥤ AddCommGrpCat.{0} :=
  (singularHomologyFunctor AddCommGrpCat.{0} n).obj R

/-! ### Singular homology of the Euclidean two-sphere -/

section SphereTwoHomology

private abbrev bdry3 : SSet.{0} := (∂Δ[3] : (Δ[3] : SSet.{0}).Subcomplex).toSSet
private abbrev bdry3Incl : bdry3 ⟶ (Δ[3] : SSet.{0}) :=
  (∂Δ[3] : (Δ[3] : SSet.{0}).Subcomplex).ι

private theorem isIso_normalized_bdry3Incl_f (R : AddCommGrpCat.{0}) {n : ℕ} (hn : n ≠ 3) :
    IsIso ((SSet.normalizedChainComplexMap bdry3Incl R).f n) := by
  by_cases hlt : n < 3
  · have huniv : (∂Δ[3] : (Δ[3] : SSet.{0}).Subcomplex).obj (op ⦋n⦌) = Set.univ :=
      SSet.boundary_obj_eq_univ n 3 hlt
    let cf : Cofan (fun _ : (Δ[3] : SSet.{0}).nonDegenerate n => R) :=
      Cofan.mk ((bdry3.normalizedChainComplex R).X n)
        (fun s => bdry3.ιNormalizedChainComplex ⟨s.1, huniv ▸ Set.mem_univ s.1⟩)
    let inv : ((Δ[3] : SSet.{0}).normalizedChainComplex R).X n ⟶
        (bdry3.normalizedChainComplex R).X n :=
      ((Δ[3] : SSet.{0}).isColimitCofanNormalizedChainComplex R n).desc cf
    refine ⟨⟨inv, ?_, ?_⟩⟩
    · apply bdry3.normalizedChainComplex_hom_ext
      intro x hx
      rw [Category.comp_id, SSet.ι_normalizedChainComplexMap_f_assoc]
      have hx' : x.val ∈ (Δ[3] : SSet.{0}).nonDegenerate n :=
        (SSet.nonDegenerate_iff_of_mono bdry3Incl x).2 hx
      exact ((Δ[3] : SSet.{0}).isColimitCofanNormalizedChainComplex R n).fac cf ⟨⟨x.val, hx'⟩⟩
    · apply (Δ[3] : SSet.{0}).normalizedChainComplex_hom_ext
      intro x hx
      rw [Category.comp_id, ← Category.assoc]
      have hfac : (Δ[3] : SSet.{0}).ιNormalizedChainComplex x ≫ inv =
          bdry3.ιNormalizedChainComplex ⟨x, huniv ▸ Set.mem_univ x⟩ :=
        ((Δ[3] : SSet.{0}).isColimitCofanNormalizedChainComplex R n).fac cf ⟨⟨x, hx⟩⟩
      rw [hfac, SSet.ι_normalizedChainComplexMap_f]
      rfl
  · have hgt : 4 ≤ n := by omega
    have h1 : IsZero ((bdry3.normalizedChainComplex R).X n) :=
      bdry3.isZero_normalizedChainComplex_X_of_hasDimensionLT R n 3 (by omega)
    have h2 : IsZero (((Δ[3] : SSet.{0}).normalizedChainComplex R).X n) :=
      (Δ[3] : SSet.{0}).isZero_normalizedChainComplex_X_of_hasDimensionLT R n 4 hgt
    exact ⟨⟨0, h1.eq_of_src _ _, h2.eq_of_src _ _⟩⟩

private theorem mono_normalized_bdry3Incl (R : AddCommGrpCat.{0}) :
    Mono (SSet.normalizedChainComplexMap bdry3Incl R) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  by_cases hn : n = 3
  · subst hn
    have h0 : IsZero ((bdry3.normalizedChainComplex R).X 3) :=
      bdry3.isZero_normalizedChainComplex_X_of_hasDimensionLT R 3 3 le_rfl
    exact ⟨fun _ _ _ => h0.eq_of_tgt _ _⟩
  · have := isIso_normalized_bdry3Incl_f R hn
    infer_instance

private theorem subsingleton_orderEmbedding_fin4 : Subsingleton (Fin 4 ↪o Fin 4) := by
  refine ⟨fun f g => ?_⟩
  have hid (h : Fin 4 ↪o Fin 4) : ∀ i : Fin 4, h i = i := by
    have h01 : (h 0 : ℕ) < (h 1 : ℕ) := h.strictMono (by decide)
    have h12 : (h 1 : ℕ) < (h 2 : ℕ) := h.strictMono (by decide)
    have h23 : (h 2 : ℕ) < (h 3 : ℕ) := h.strictMono (by decide)
    have h3 : (h 3 : ℕ) < 4 := (h 3).isLt
    intro i
    fin_cases i
    · exact Fin.ext (by change (h 0 : ℕ) = 0; omega)
    · exact Fin.ext (by change (h 1 : ℕ) = 1; omega)
    · exact Fin.ext (by change (h 2 : ℕ) = 2; omega)
    · exact Fin.ext (by change (h 3 : ℕ) = 3; omega)
  ext i
  exact congrArg Fin.val ((hid f i).trans (hid g i).symm)

private def delta3TopNondegIso (R : AddCommGrpCat.{0}) :
    ((Δ[3] : SSet.{0}).normalizedChainComplex R).X 3 ≅ R := by
  have : Subsingleton (Fin 4 ↪o Fin 4) := subsingleton_orderEmbedding_fin4
  have : Subsingleton ((Δ[3] : SSet.{0}).nonDegenerate 3) :=
    (SSet.stdSimplex.nonDegenerateEquiv (n := 3) (d := 3)).injective.subsingleton
  let top : (Δ[3] : SSet.{0}).nonDegenerate 3 :=
    (SSet.stdSimplex.nonDegenerateEquiv (n := 3) (d := 3)).symm (OrderIso.refl (Fin 4)).toOrderEmbedding
  let cf : Cofan (fun _ : (Δ[3] : SSet.{0}).nonDegenerate 3 => R) :=
    Cofan.mk R (fun _ => 𝟙 R)
  refine
    { hom := ((Δ[3] : SSet.{0}).isColimitCofanNormalizedChainComplex R 3).desc cf
      inv := (Δ[3] : SSet.{0}).ιNormalizedChainComplex top.1
      hom_inv_id := by
        apply (Δ[3] : SSet.{0}).normalizedChainComplex_hom_ext
        intro x hx
        rw [Category.comp_id, ← Category.assoc]
        have hfac : (Δ[3] : SSet.{0}).ιNormalizedChainComplex x ≫
            ((Δ[3] : SSet.{0}).isColimitCofanNormalizedChainComplex R 3).desc cf = 𝟙 R :=
          ((Δ[3] : SSet.{0}).isColimitCofanNormalizedChainComplex R 3).fac cf ⟨⟨x, hx⟩⟩
        rw [hfac, Category.id_comp]
        have heq : (⟨x, hx⟩ : (Δ[3] : SSet.{0}).nonDegenerate 3) = top := Subsingleton.elim _ _
        exact congrArg (fun s : (Δ[3] : SSet.{0}).nonDegenerate 3 =>
          (Δ[3] : SSet.{0}).ιNormalizedChainComplex s.1) heq.symm
      inv_hom_id := ((Δ[3] : SSet.{0}).isColimitCofanNormalizedChainComplex R 3).fac cf ⟨top⟩ }

private theorem pair_bdry3_homology (R : AddCommGrpCat.{0}) :
    Nonempty ((SSetPair.of bdry3Incl).homology R 3 ≅ R) ∧
      ∀ m : ℕ, m ≠ 3 → IsZero ((SSetPair.of bdry3Incl).homology R m) := by
  let P := SSetPair.of bdry3Incl
  let fN := SSet.normalizedChainComplexMap bdry3Incl R
  have : Mono fN := mono_normalized_bdry3Incl R
  let Q := cokernel fN
  let S₁ := P.chainComplexShortComplex R
  let S₂ := ShortComplex.mk fN (cokernel.π fN) (cokernel.condition fN)
  have hS₁ : S₁.ShortExact := P.shortExact_chainComplexShortComplex R
  have hS₂ : S₂.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel fN) }
  let qCocone : CokernelCofork (SSet.chainComplexMap P.hom R) :=
    CokernelCofork.ofπ ((Δ[3] : SSet.{0}).toNormalizedChainComplex R ≫ cokernel.π fN) (by
      change SSet.chainComplexMap bdry3Incl R ≫
        (Δ[3] : SSet.{0}).toNormalizedChainComplex R ≫ cokernel.π fN = 0
      rw [← Category.assoc, ← SSet.toNormalizedChainComplex_normalizedChainComplexMap bdry3Incl R,
        Category.assoc, cokernel.condition, comp_zero])
  let qMap : P.chainComplex R ⟶ Q :=
    (P.isColimitCokernelCoforkChainComplex R).desc qCocone
  let φ : S₁ ⟶ S₂ :=
    { τ₁ := bdry3.toNormalizedChainComplex R
      τ₂ := (Δ[3] : SSet.{0}).toNormalizedChainComplex R
      τ₃ := qMap
      comm₁₂ := SSet.toNormalizedChainComplex_normalizedChainComplexMap bdry3Incl R
      comm₂₃ := ((P.isColimitCokernelCoforkChainComplex R).fac qCocone WalkingParallelPair.one).symm }
  have hq : QuasiIso qMap :=
    HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hS₁ hS₂
      (inferInstanceAs (QuasiIso (bdry3.toNormalizedChainComplex R)))
      (inferInstanceAs (QuasiIso ((Δ[3] : SSet.{0}).toNormalizedChainComplex R)))
  have hEvalCok (m : ℕ) : IsColimit (CokernelCofork.ofπ ((cokernel.π fN).f m)
      (by
        have hc := congrArg (fun g : _ ⟶ Q => g.f m) (cokernel.condition fN)
        simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using hc)) :=
    CokernelCofork.mapIsColimit _ (cokernelIsCokernel fN) (HomologicalComplex.eval _ _ m)
  have hQzero : ∀ m : ℕ, m ≠ 3 → IsZero (Q.X m) := by
    intro m hm
    have : IsIso (fN.f m) := isIso_normalized_bdry3Incl_f R hm
    have hπ : (cokernel.π fN).f m = 0 := by
      rw [← cancel_epi (fN.f m), comp_zero]
      have hc := congrArg (fun g : _ ⟶ Q => g.f m) (cokernel.condition fN)
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using hc
    have : Epi ((cokernel.π fN).f m) := Cofork.IsColimit.epi (hEvalCok m)
    rw [IsZero.iff_id_eq_zero, ← cancel_epi ((cokernel.π fN).f m), hπ, zero_comp, comp_zero]
  have hQ3 : Q.X 3 ≅ R := by
    have h0 : IsZero ((bdry3.normalizedChainComplex R).X 3) :=
      bdry3.isZero_normalizedChainComplex_X_of_hasDimensionLT R 3 3 le_rfl
    have hf0 : fN.f 3 = 0 := h0.eq_of_src _ _
    have : IsIso ((cokernel.π fN).f 3) :=
      CokernelCofork.IsColimit.isIso_π _ (hEvalCok 3) hf0
    exact (asIso ((cokernel.π fN).f 3)).symm ≪≫ delta3TopNondegIso R
  have hH3 : Q.homology 3 ≅ R := by
    have hd1 : (Q.sc' 4 3 2).f = 0 := (hQzero 4 (by decide)).eq_of_src _ _
    have hd2 : (Q.sc' 4 3 2).g = 0 := (hQzero 2 (by decide)).eq_of_tgt _ _
    exact (HomologicalComplex.homologyIsoSc' Q 4 3 2 (by simp) (by simp)) ≪≫
      (ShortComplex.LeftHomologyData.ofZeros (Q.sc' 4 3 2) hd1 hd2).homologyIso ≪≫ hQ3
  have hqIso (m : ℕ) : IsIso (HomologicalComplex.homologyMap qMap m) := by
    rw [← quasiIsoAt_iff_isIso_homologyMap]
    infer_instance
  constructor
  · exact ⟨@asIso _ _ _ _ (HomologicalComplex.homologyMap qMap 3) (hqIso 3) ≪≫ hH3⟩
  · intro m hm
    have hQm : IsZero (Q.homology m) :=
      (HomologicalComplex.ExactAt.of_isZero (hQzero m hm)).isZero_homology
    exact hQm.of_iso (@asIso _ _ _ _ (HomologicalComplex.homologyMap qMap m) (hqIso m))

private theorem contractible_realize_delta3 :
    ContractibleSpace |(Δ[3] : SSet.{0})| := by
  let e : |(Δ[3] : SSet.{0})| ≃ₜ Convexity.StdSimplex ℝ (Fin 4) :=
    (TopCat.homeoOfIso (SSet.toTopSimplex.app ⦋3⦌)).trans Homeomorph.ulift
  let vertex : Convexity.StdSimplex ℝ (Fin 4) := .single 0
  let contraction (p : I × Convexity.StdSimplex ℝ (Fin 4)) :=
    Convexity.convexCombPair (R := ℝ) (unitInterval.symm p.1) p.1
      (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) p.2 vertex
  have hcont : Continuous contraction := by
    rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
    refine continuous_pi fun i ↦ ?_
    simp only [contraction, Function.comp_apply, Convexity.StdSimplex.weights_convexCombPair,
      unitInterval.coe_symm_eq, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    fun_prop
  have : ContractibleSpace (Convexity.StdSimplex ℝ (Fin 4)) :=
    (contractible_iff_id_nullhomotopic _).2 ⟨vertex,
      ⟨⟨⟨contraction, hcont⟩, by intro x; simp [contraction], by intro x; simp [contraction]⟩⟩⟩
  exact e.contractibleSpace

/-- Exact singular homology of `EuclideanSphere 2` in degree 2: `H₂(S²; R) ≅ R`. -/
theorem nonempty_singularHomologySphereTwoIso (R : AddCommGrpCat.{0}) :
    Nonempty (((singularHomologyFunctor AddCommGrpCat.{0} 2).obj R).obj
      (TopCat.of (EuclideanSphere 2)) ≅ R) := by
  let P := SSetPair.of bdry3Incl
  have hD3 : IsZero ((Δ[3] : SSet.{0}).homology R 3) :=
    isZero_sSet_homology_of_contractible_realization Δ[3] contractible_realize_delta3 R (by decide)
  have hD2 : IsZero ((Δ[3] : SSet.{0}).homology R 2) :=
    isZero_sSet_homology_of_contractible_realization Δ[3] contractible_realize_delta3 R (by decide)
  have : Mono (P.homologyδ R 3 2 rfl) :=
    ShortComplex.Exact.mono_g (P.homology_exact₃ R 3 2 rfl) (hD3.eq_of_src _ _)
  have : Epi (P.homologyδ R 3 2 rfl) :=
    ShortComplex.Exact.epi_f (P.homology_exact₁ R 3 2 rfl) (hD2.eq_of_tgt _ _)
  have : IsIso (P.homologyδ R 3 2 rfl) := isIso_of_mono_of_epi _
  obtain ⟨eP3⟩ := (pair_bdry3_homology R).1
  let eTop : |bdry3| ≅ TopCat.of (EuclideanSphere 2) :=
    TopCat.isoOfHomeo (SingularSphereComparison.realizedBoundarySphereHomeo 2)
  exact ⟨((H R 2).mapIso eTop).symm ≪≫ (sSetToSingularIso bdry3 R 2).symm ≪≫
    (asIso (P.homologyδ R 3 2 rfl)).symm ≪≫ eP3⟩

/-- Singular homology of `EuclideanSphere 2` vanishes in all degrees other than `0` and `2`. -/
theorem isZero_singularHomologySphereTwo (R : AddCommGrpCat.{0})
    (m : ℕ) (hm0 : m ≠ 0) (hm2 : m ≠ 2) :
    IsZero (((singularHomologyFunctor AddCommGrpCat.{0} m).obj R).obj
      (TopCat.of (EuclideanSphere 2))) := by
  let P := SSetPair.of bdry3Incl
  have hDm : IsZero ((Δ[3] : SSet.{0}).homology R m) :=
    isZero_sSet_homology_of_contractible_realization Δ[3] contractible_realize_delta3 R hm0
  have hPm1 : IsZero (P.homology R (m + 1)) :=
    (pair_bdry3_homology R).2 (m + 1) (by omega)
  have hBm : IsZero (bdry3.homology R m) := by
    have hEx := P.homology_exact₁ R (m + 1) m rfl
    have : Mono (SSet.homologyMap bdry3Incl R m) :=
      hEx.mono_g (hPm1.eq_of_src _ _)
    rw [IsZero.iff_id_eq_zero, ← cancel_mono (SSet.homologyMap bdry3Incl R m),
      Category.id_comp, zero_comp]
    exact hDm.eq_of_tgt _ _
  let eTop : |bdry3| ≅ TopCat.of (EuclideanSphere 2) :=
    TopCat.isoOfHomeo (SingularSphereComparison.realizedBoundarySphereHomeo 2)
  exact hBm.of_iso (((H R m).mapIso eTop).symm ≪≫ (sSetToSingularIso bdry3 R m).symm)

private instance pathConnectedSpace_euclideanSphereTwo :
    PathConnectedSpace (TopCat.of (EuclideanSphere 2)) :=
  isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by
      rw [finrank_euclideanSpace_fin]; decide)) (0 : EuclideanSpace ℝ (Fin 3)) zero_le_one)

/-- Canonical degree-0 singular homology isomorphism `H₀(S²; R) ≅ R`, given by the augmentation
`TopCat.singularHomology₀ε`. -/
def singularHomologyZeroSphereTwoIso (R : AddCommGrpCat.{0}) :
    ((singularHomologyFunctor AddCommGrpCat.{0} 0).obj R).obj (TopCat.of (EuclideanSphere 2)) ≅ R :=
  asIso (TopCat.singularHomology₀ε (TopCat.of (EuclideanSphere 2)) R)

end SphereTwoHomology

/-! ### Action of `SpherePower.powerMap` on singular homology -/

namespace SpherePower

/-- The 0-th vertex of `∂Δ[3]`. -/
private def bdry3Vertex : (Δ[0] : SSet.{0}) ⟶ bdry3 :=
  SSet.Subcomplex.lift (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0)) (by
    intro m y hy
    rcases hy with ⟨x, rfl⟩
    rw [SSet.mem_boundary_iff_notMem_range]
    refine ⟨1, ?_⟩
    rintro ⟨i, hi⟩
    have h0 : (0 : Fin 4) = 1 := hi
    exact absurd h0 (by decide))

private instance : Mono bdry3Vertex := by
  have hcomp : bdry3Vertex ≫ bdry3Incl =
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0) :=
    SSet.Subcomplex.lift_ι _ _
  have : Mono (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0) :
      (Δ[0] : SSet.{0}) ⟶ Δ[3]) := by
    rw [NatTrans.mono_iff_mono_app]
    intro m
    rw [mono_iff_injective]
    intro x y _
    apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    ext i
    exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
  exact mono_of_mono_fac hcomp

/-- Simplicial wedge sum `∂Δ[3] ∨ ∂Δ[3]`. -/
private abbrev bdry3Wedge : SSet.{0} := pushout bdry3Vertex bdry3Vertex

private def bdry3Const : bdry3 ⟶ bdry3 :=
  SSet.stdSimplex.isTerminalObj₀.from bdry3 ≫ bdry3Vertex

private theorem bdry3Vertex_const : bdry3Vertex ≫ bdry3Const = bdry3Vertex := by
  change bdry3Vertex ≫ SSet.stdSimplex.isTerminalObj₀.from bdry3 ≫ bdry3Vertex = bdry3Vertex
  have h1 : bdry3Vertex ≫ SSet.stdSimplex.isTerminalObj₀.from bdry3 = 𝟙 (Δ[0] : SSet.{0}) :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← Category.assoc, h1, Category.id_comp]

private def bdry3WedgeProj₁ : bdry3Wedge ⟶ bdry3 :=
  pushout.desc (𝟙 bdry3) bdry3Const (by rw [Category.comp_id, bdry3Vertex_const])

private def bdry3WedgeProj₂ : bdry3Wedge ⟶ bdry3 :=
  pushout.desc bdry3Const (𝟙 bdry3) (by rw [Category.comp_id, bdry3Vertex_const])

/-- Joint injectivity of the two fold projections on the homology of `∂Δ[3] ∨ ∂Δ[3]`. -/
private theorem bdry3Wedge_proj_jointly_injective (R : AddCommGrpCat.{0}) (m : ℕ)
    {A : AddCommGrpCat.{0}} (α β : A ⟶ bdry3Wedge.homology R m)
    (h1 : α ≫ SSet.homologyMap bdry3WedgeProj₁ R m = β ≫ SSet.homologyMap bdry3WedgeProj₁ R m)
    (h2 : α ≫ SSet.homologyMap bdry3WedgeProj₂ R m = β ≫ SSet.homologyMap bdry3WedgeProj₂ R m) :
    α = β := by
  let inl := pushout.inl bdry3Vertex bdry3Vertex
  let inr := pushout.inr bdry3Vertex bdry3Vertex
  have : Mono inl := MorphismProperty.IsStableUnderCobaseChange.of_isPushout
    (P := MorphismProperty.monomorphisms SSet.{0}) (IsPushout.of_hasPushout bdry3Vertex bdry3Vertex)
    inferInstance
  let P₀ := SSetPair.of bdry3Vertex
  let P₁ := SSetPair.of inl
  let φ : P₀ ⟶ P₁ := SSetPair.homMk bdry3Vertex inr pushout.condition
  have : IsIso (SSetPair.chainComplexMap φ R) :=
    isIso_sSetPair_chainComplexMap_of_isPushout R (IsPushout.of_hasPushout bdry3Vertex bdry3Vertex)
  let ψ : P₁ ⟶ P₀ := SSetPair.homMk (SSet.stdSimplex.isTerminalObj₀.from bdry3) bdry3WedgeProj₂ (by
    change SSet.stdSimplex.isTerminalObj₀.from bdry3 ≫ bdry3Vertex = inl ≫ bdry3WedgeProj₂
    exact (pushout.inl_desc bdry3Const (𝟙 bdry3) _).symm)
  have hφψ : φ ≫ ψ = 𝟙 P₀ := by
    apply MorphismProperty.Arrow.Hom.ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · change inr ≫ bdry3WedgeProj₂ = 𝟙 bdry3
      exact pushout.inr_desc bdry3Const (𝟙 bdry3) _
  have : IsIso (SSetPair.homologyMap ψ R m) := by
    have h1' : SSetPair.homologyMap φ R m ≫ SSetPair.homologyMap ψ R m = 𝟙 _ := by
      rw [← SSetPair.homologyMap_comp, hφψ, SSetPair.homologyMap_id]
    have : IsIso (SSetPair.homologyMap φ R m) :=
      (HomologicalComplex.homologyFunctor AddCommGrpCat.{0} _ m).map_isIso _
    have : IsIso (SSetPair.homologyMap φ R m ≫ SSetPair.homologyMap ψ R m) := by
      rw [h1']; infer_instance
    exact IsIso.of_isIso_comp_left (SSetPair.homologyMap φ R m) (SSetPair.homologyMap ψ R m)
  suffices hdiff : α - β = 0 from sub_eq_zero.mp hdiff
  let δ : A ⟶ P₁.right.homology R m := α - β
  have hd1 : δ ≫ SSet.homologyMap bdry3WedgeProj₁ R m = 0 := by
    change (α - β) ≫ SSet.homologyMap bdry3WedgeProj₁ R m = 0
    rw [Preadditive.sub_comp, h1, sub_self]
  have hd2 : δ ≫ SSet.homologyMap bdry3WedgeProj₂ R m = 0 := by
    change (α - β) ≫ SSet.homologyMap bdry3WedgeProj₂ R m = 0
    rw [Preadditive.sub_comp, h2, sub_self]
  have hπψ : P₁.homologyπ R m ≫ SSetPair.homologyMap ψ R m =
      SSet.homologyMap bdry3WedgeProj₂ R m ≫ P₀.homologyπ R m := by
    have hc : P₁.chainComplexπ R ≫ SSetPair.chainComplexMap ψ R =
        SSet.chainComplexMap bdry3WedgeProj₂ R ≫ P₀.chainComplexπ R :=
      (((SSetPair.chainComplexFunctorπ AddCommGrpCat.{0}).app R).naturality ψ).symm
    exact (HomologicalComplex.homologyMap_comp _ _ m).symm.trans
      ((congrArg (fun g => HomologicalComplex.homologyMap g m) hc).trans
        (HomologicalComplex.homologyMap_comp _ _ m))
  have hdπ : δ ≫ P₁.homologyπ R m = 0 := by
    apply (cancel_mono (SSetPair.homologyMap ψ R m)).1
    rw [Category.assoc, hπψ]
    change (δ ≫ SSet.homologyMap bdry3WedgeProj₂ R m) ≫ P₀.homologyπ R m =
      0 ≫ SSetPair.homologyMap ψ R m
    rw [hd2]
    exact zero_comp.trans zero_comp.symm
  ext a
  have hmem : P₁.homologyπ R m (δ a) = 0 := ConcreteCategory.congr_hom hdπ a
  have hex := (ShortComplex.ab_exact_iff _).1 (P₁.homology_exact₂ R m) (δ a) hmem
  obtain ⟨y, hy⟩ := hex
  have hq1_inl : SSet.homologyMap P₁.hom R m ≫ SSet.homologyMap bdry3WedgeProj₁ R m = 𝟙 _ := by
    change SSet.homologyMap inl R m ≫ SSet.homologyMap bdry3WedgeProj₁ R m = 𝟙 _
    rw [← SSet.homologyMap_comp]
    have : inl ≫ bdry3WedgeProj₁ = 𝟙 bdry3 := pushout.inl_desc _ _ _
    rw [this, SSet.homologyMap_id]
  have hy0 : y = 0 := by
    have h1y : SSet.homologyMap bdry3WedgeProj₁ R m (SSet.homologyMap P₁.hom R m y) = y :=
      ConcreteCategory.congr_hom hq1_inl y
    have h2y : SSet.homologyMap bdry3WedgeProj₁ R m (δ a) = 0 :=
      ConcreteCategory.congr_hom hd1 a
    exact h1y.symm.trans ((congrArg _ hy).trans h2y)
  change δ a = 0
  rw [← hy, hy0, map_zero]

/-- Topological wedge sum `S² ∨_o S²` based at `o : EuclideanSphere 2`. -/
private abbrev sphereWedge (o : EuclideanSphere 2) : TopCat.{0} :=
  pushout (TopCat.ofHom (ContinuousMap.const PUnit o))
    (TopCat.ofHom (ContinuousMap.const PUnit o))

private def sphereWedgeInl (o : EuclideanSphere 2) :
    TopCat.of (EuclideanSphere 2) ⟶ sphereWedge o :=
  pushout.inl _ _

private def sphereWedgeInr (o : EuclideanSphere 2) :
    TopCat.of (EuclideanSphere 2) ⟶ sphereWedge o :=
  pushout.inr _ _

private def sphereWedgeProj₁ (o : EuclideanSphere 2) :
    sphereWedge o ⟶ TopCat.of (EuclideanSphere 2) :=
  pushout.desc (𝟙 _) (TopCat.ofHom (ContinuousMap.const _ o)) (by ext _; rfl)

private def sphereWedgeProj₂ (o : EuclideanSphere 2) :
    sphereWedge o ⟶ TopCat.of (EuclideanSphere 2) :=
  pushout.desc (TopCat.ofHom (ContinuousMap.const _ o)) (𝟙 _) (by ext _; rfl)

private def deltaZeroPt : |(Δ[0] : SSet.{0})| :=
  SSet.toTopSimplex.inv.app ⦋0⦌ (ULift.up (Convexity.StdSimplex.single (0 : Fin 1)))

private theorem subsingleton_realize_deltaZero : Subsingleton |(Δ[0] : SSet.{0})| := by
  let e : |(Δ[0] : SSet.{0})| ≃ₜ Convexity.StdSimplex ℝ (Fin 1) :=
    (TopCat.homeoOfIso (SSet.toTopSimplex.app ⦋0⦌)).trans Homeomorph.ulift
  have : Subsingleton (Convexity.StdSimplex ℝ (Fin 1)) := by
    refine ⟨fun a b => ?_⟩
    apply Convexity.StdSimplex.ext
    apply Finsupp.ext
    intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have ha := a.total
    have hb := b.total
    rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_unique] at ha hb
    exact ha.trans hb.symm
  exact e.injective.subsingleton

/-- A homeomorphism `|∂Δ[3]| ≃ₜ S²` taking the realized vertex `|v₀|` to `o`. -/
private def sphereHomeoAt (o : EuclideanSphere 2) : |bdry3| ≃ₜ EuclideanSphere 2 :=
  let h := SingularSphereComparison.realizedBoundarySphereHomeo 2
  let x₀ := h (SSet.toTop.map bdry3Vertex deltaZeroPt)
  h.trans ((onePointCubeInteriorSphere x₀).symm.trans (onePointCubeInteriorSphere o))

private theorem sphereHomeoAt_vertex (o : EuclideanSphere 2) (u : |(Δ[0] : SSet.{0})|) :
    sphereHomeoAt o (SSet.toTop.map bdry3Vertex u) = o := by
  have hu : u = deltaZeroPt := subsingleton_realize_deltaZero.elim _ _
  subst hu
  dsimp [sphereHomeoAt]
  let x₀ := SingularSphereComparison.realizedBoundarySphereHomeo 2
    (SSet.toTop.map bdry3Vertex deltaZeroPt)
  have h1 : (onePointCubeInteriorSphere x₀).symm x₀ = OnePoint.infty :=
    (onePointCubeInteriorSphere x₀).symm_apply_eq.mpr (onePointCubeInteriorSphere_infty x₀).symm
  change onePointCubeInteriorSphere o ((onePointCubeInteriorSphere x₀).symm x₀) = o
  rw [h1, onePointCubeInteriorSphere_infty]

private def deltaZeroIsoPUnit : |(Δ[0] : SSet.{0})| ≅ TopCat.of PUnit :=
  TopCat.isoOfHomeo
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => deltaZeroPt
      left_inv := fun _ => subsingleton_realize_deltaZero.elim _ _
      right_inv := fun _ => rfl
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }

private def sphereHomeoAtIso (o : EuclideanSphere 2) :
    |bdry3| ≅ TopCat.of (EuclideanSphere 2) :=
  TopCat.isoOfHomeo (sphereHomeoAt o)

private theorem bdry3Vertex_sphereHomeoAt (o : EuclideanSphere 2) :
    SSet.toTop.map bdry3Vertex ≫ (sphereHomeoAtIso o).hom =
      deltaZeroIsoPUnit.hom ≫ TopCat.ofHom (ContinuousMap.const PUnit o) := by
  apply TopCat.ext
  intro u
  exact sphereHomeoAt_vertex o u

private def realizedWedgeCocone (o : EuclideanSphere 2) :
    PushoutCocone (SSet.toTop.map bdry3Vertex) (SSet.toTop.map bdry3Vertex) :=
  PushoutCocone.mk
    ((sphereHomeoAtIso o).hom ≫ sphereWedgeInl o)
    ((sphereHomeoAtIso o).hom ≫ sphereWedgeInr o) (by
      rw [← Category.assoc, bdry3Vertex_sphereHomeoAt, Category.assoc]
      symm
      rw [← Category.assoc, bdry3Vertex_sphereHomeoAt, Category.assoc]
      exact (deltaZeroIsoPUnit.hom ≫= pushout.condition).symm)

private def isColimit_realizedWedgeCocone (o : EuclideanSphere 2) :
    IsColimit (realizedWedgeCocone o) := by
  let eS := sphereHomeoAtIso o
  refine PushoutCocone.IsColimit.mk _
    (fun s => pushout.desc (eS.inv ≫ s.inl) (eS.inv ≫ s.inr) (by
      rw [← cancel_epi deltaZeroIsoPUnit.hom, ← Category.assoc, ← bdry3Vertex_sphereHomeoAt,
        Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, ← bdry3Vertex_sphereHomeoAt,
        Category.assoc, Iso.hom_inv_id_assoc]
      exact s.condition))
    (fun s => by simp [sphereWedgeInl, eS])
    (fun s => by simp [sphereWedgeInr, eS])
    (fun s m hm1 hm2 => by
      apply pushout.hom_ext
      · rw [← cancel_epi eS.hom, ← Category.assoc]
        simpa [sphereWedgeInl, eS] using hm1
      · rw [← cancel_epi eS.hom, ← Category.assoc]
        simpa [sphereWedgeInr, eS] using hm2)

/-- Identification of the realized simplicial wedge `|∂Δ[3] ∨ ∂Δ[3]|` with `S² ∨_o S²`. -/
private def realizedWedgeIso (o : EuclideanSphere 2) :
    |bdry3Wedge| ≅ sphereWedge o :=
  ((IsPushout.of_hasPushout bdry3Vertex bdry3Vertex).map SSet.toTop).isColimit.coconePointUniqueUpToIso
    (isColimit_realizedWedgeCocone o)

private theorem realizedWedgeIso_inl (o : EuclideanSphere 2) :
    SSet.toTop.map (pushout.inl bdry3Vertex bdry3Vertex) ≫ (realizedWedgeIso o).hom =
      (sphereHomeoAtIso o).hom ≫ sphereWedgeInl o :=
  ((IsPushout.of_hasPushout bdry3Vertex bdry3Vertex).map
    SSet.toTop).isColimit.comp_coconePointUniqueUpToIso_hom
    (isColimit_realizedWedgeCocone o) WalkingSpan.left

private theorem realizedWedgeIso_inr (o : EuclideanSphere 2) :
    SSet.toTop.map (pushout.inr bdry3Vertex bdry3Vertex) ≫ (realizedWedgeIso o).hom =
      (sphereHomeoAtIso o).hom ≫ sphereWedgeInr o :=
  ((IsPushout.of_hasPushout bdry3Vertex bdry3Vertex).map
    SSet.toTop).isColimit.comp_coconePointUniqueUpToIso_hom
    (isColimit_realizedWedgeCocone o) WalkingSpan.right

private theorem realizedWedgeIso_proj₁ (o : EuclideanSphere 2) :
    (realizedWedgeIso o).hom ≫ sphereWedgeProj₁ o =
      SSet.toTop.map bdry3WedgeProj₁ ≫ (sphereHomeoAtIso o).hom := by
  apply ((IsPushout.of_hasPushout bdry3Vertex bdry3Vertex).map SSet.toTop).hom_ext
  · rw [← Category.assoc, realizedWedgeIso_inl, Category.assoc]
    have hp1 : sphereWedgeInl o ≫ sphereWedgeProj₁ o = 𝟙 _ := pushout.inl_desc _ _ _
    have hq1 : pushout.inl bdry3Vertex bdry3Vertex ≫ bdry3WedgeProj₁ = 𝟙 bdry3 :=
      pushout.inl_desc _ _ _
    rw [hp1, Category.comp_id, ← CategoryTheory.Functor.map_comp_assoc, hq1,
      CategoryTheory.Functor.map_id, Category.id_comp]
  · rw [← Category.assoc, realizedWedgeIso_inr, Category.assoc]
    have hp2 : sphereWedgeInr o ≫ sphereWedgeProj₁ o =
        TopCat.ofHom (ContinuousMap.const (TopCat.of (EuclideanSphere 2)) o) :=
      pushout.inr_desc _ _ _
    have hq2 : pushout.inr bdry3Vertex bdry3Vertex ≫ bdry3WedgeProj₁ = bdry3Const :=
      pushout.inr_desc _ _ _
    rw [hp2, ← CategoryTheory.Functor.map_comp_assoc, hq2]
    apply TopCat.ext
    intro x
    change o = sphereHomeoAt o
      (SSet.toTop.map (SSet.stdSimplex.isTerminalObj₀.from bdry3 ≫ bdry3Vertex) x)
    rw [SSet.toTop.map_comp]
    exact (sphereHomeoAt_vertex o _).symm

private theorem realizedWedgeIso_proj₂ (o : EuclideanSphere 2) :
    (realizedWedgeIso o).hom ≫ sphereWedgeProj₂ o =
      SSet.toTop.map bdry3WedgeProj₂ ≫ (sphereHomeoAtIso o).hom := by
  apply ((IsPushout.of_hasPushout bdry3Vertex bdry3Vertex).map SSet.toTop).hom_ext
  · rw [← Category.assoc, realizedWedgeIso_inl, Category.assoc]
    have hp1 : sphereWedgeInl o ≫ sphereWedgeProj₂ o =
        TopCat.ofHom (ContinuousMap.const (TopCat.of (EuclideanSphere 2)) o) :=
      pushout.inl_desc _ _ _
    have hq1 : pushout.inl bdry3Vertex bdry3Vertex ≫ bdry3WedgeProj₂ = bdry3Const :=
      pushout.inl_desc _ _ _
    rw [hp1, ← CategoryTheory.Functor.map_comp_assoc, hq1]
    apply TopCat.ext
    intro x
    change o = sphereHomeoAt o
      (SSet.toTop.map (SSet.stdSimplex.isTerminalObj₀.from bdry3 ≫ bdry3Vertex) x)
    rw [SSet.toTop.map_comp]
    exact (sphereHomeoAt_vertex o _).symm
  · rw [← Category.assoc, realizedWedgeIso_inr, Category.assoc]
    have hp2 : sphereWedgeInr o ≫ sphereWedgeProj₂ o = 𝟙 _ := pushout.inr_desc _ _ _
    have hq2 : pushout.inr bdry3Vertex bdry3Vertex ≫ bdry3WedgeProj₂ = 𝟙 bdry3 :=
      pushout.inr_desc _ _ _
    rw [hp2, Category.comp_id, ← CategoryTheory.Functor.map_comp_assoc, hq2,
      CategoryTheory.Functor.map_id, Category.id_comp]

/-- Joint injectivity of the topological wedge projections on singular homology. -/
private theorem sphereWedge_proj_jointly_injective (o : EuclideanSphere 2)
    (R : AddCommGrpCat.{0}) (m : ℕ) {A : AddCommGrpCat.{0}}
    (α β : A ⟶ (H R m).obj (sphereWedge o))
    (h1 : α ≫ (H R m).map (sphereWedgeProj₁ o) = β ≫ (H R m).map (sphereWedgeProj₁ o))
    (h2 : α ≫ (H R m).map (sphereWedgeProj₂ o) = β ≫ (H R m).map (sphereWedgeProj₂ o)) :
    α = β := by
  let eW : bdry3Wedge.homology R m ≅ (H R m).obj (sphereWedge o) :=
    sSetToSingularIso bdry3Wedge R m ≪≫ (H R m).mapIso (realizedWedgeIso o)
  let eS : bdry3.homology R m ≅ (H R m).obj (TopCat.of (EuclideanSphere 2)) :=
    sSetToSingularIso bdry3 R m ≪≫ (H R m).mapIso (sphereHomeoAtIso o)
  have hp1 : eW.hom ≫ (H R m).map (sphereWedgeProj₁ o) =
      SSet.homologyMap bdry3WedgeProj₁ R m ≫ eS.hom := by
    dsimp [eW, eS]
    rw [Category.assoc, ← (H R m).map_comp, realizedWedgeIso_proj₁, (H R m).map_comp,
      sSetToSingularIso_naturality_assoc]
  have hp2 : eW.hom ≫ (H R m).map (sphereWedgeProj₂ o) =
      SSet.homologyMap bdry3WedgeProj₂ R m ≫ eS.hom := by
    dsimp [eW, eS]
    rw [Category.assoc, ← (H R m).map_comp, realizedWedgeIso_proj₂, (H R m).map_comp,
      sSetToSingularIso_naturality_assoc]
  have hp1' : eW.inv ≫ SSet.homologyMap bdry3WedgeProj₁ R m ≫ eS.hom =
      (H R m).map (sphereWedgeProj₁ o) := by
    rw [← hp1, Iso.inv_hom_id_assoc]
  have hp2' : eW.inv ≫ SSet.homologyMap bdry3WedgeProj₂ R m ≫ eS.hom =
      (H R m).map (sphereWedgeProj₂ o) := by
    rw [← hp2, Iso.inv_hom_id_assoc]
  apply (cancel_mono eW.inv).1
  apply bdry3Wedge_proj_jointly_injective R m
  · apply (cancel_mono eS.hom).1
    rw [Category.assoc, Category.assoc, Category.assoc, hp1', Category.assoc, hp1']
    exact h1
  · apply (cancel_mono eS.hom).1
    rw [Category.assoc, Category.assoc, Category.assoc, hp2', Category.assoc, hp2']
    exact h2

/-- The equator pinch map `S² → S² ∨_o S²` corresponding to `GenLoop.transAt 0`. -/
private def spherePinch (o : EuclideanSphere 2) :
    C(EuclideanSphere 2, sphereWedge o) :=
  let base : sphereWedge o := sphereWedgeInl o o
  let hseam : sphereWedgeInr o o = base :=
    (ConcreteCategory.congr_hom (pushout.condition
      (f := TopCat.ofHom (ContinuousMap.const PUnit o))
      (g := TopCat.ofHom (ContinuousMap.const PUnit o))) PUnit.unit).symm
  let c1 : GenLoop (Fin 2) (sphereWedge o) base :=
    ⟨(sphereWedgeInl o).hom.comp (sphereCube o),
      fun _ ht => congrArg (sphereWedgeInl o) (sphereCube_boundary o ht)⟩
  let c2 : GenLoop (Fin 2) (sphereWedge o) base :=
    ⟨(sphereWedgeInr o).hom.comp (sphereCube o),
      fun _ ht => (congrArg (sphereWedgeInr o) (sphereCube_boundary o ht)).trans hseam⟩
  sphereMapOfGenLoop o (GenLoop.transAt 0 c1 c2)

private theorem proj₁_comp_spherePinch_homotopic (o : EuclideanSphere 2) :
    ((sphereWedgeProj₁ o).hom.comp (spherePinch o)).Homotopic
      (ContinuousMap.id (EuclideanSphere 2)) := by
  let base : sphereWedge o := sphereWedgeInl o o
  let hseam : sphereWedgeInr o o = base :=
    (ConcreteCategory.congr_hom (pushout.condition
      (f := TopCat.ofHom (ContinuousMap.const PUnit o))
      (g := TopCat.ofHom (ContinuousMap.const PUnit o))) PUnit.unit).symm
  let c1 : GenLoop (Fin 2) (sphereWedge o) base :=
    ⟨(sphereWedgeInl o).hom.comp (sphereCube o),
      fun _ ht => congrArg (sphereWedgeInl o) (sphereCube_boundary o ht)⟩
  let c2 : GenLoop (Fin 2) (sphereWedge o) base :=
    ⟨(sphereWedgeInr o).hom.comp (sphereCube o),
      fun _ ht => (congrArg (sphereWedgeInr o) (sphereCube_boundary o ht)).trans hseam⟩
  let idC : GenLoop (Fin 2) (EuclideanSphere 2) o :=
    ⟨sphereCube o, fun _ ht => sphereCube_boundary o ht⟩
  have hinl (y : EuclideanSphere 2) : sphereWedgeProj₁ o (sphereWedgeInl o y) = y :=
    ConcreteCategory.congr_hom (pushout.inl_desc (𝟙 (TopCat.of (EuclideanSphere 2)))
      (TopCat.ofHom (ContinuousMap.const _ o)) _) y
  have hinr (y : EuclideanSphere 2) : sphereWedgeProj₁ o (sphereWedgeInr o y) = o :=
    ConcreteCategory.congr_hom (pushout.inr_desc (𝟙 (TopCat.of (EuclideanSphere 2)))
      (TopCat.ofHom (ContinuousMap.const _ o)) _) y
  have hcomp : (((sphereWedgeProj₁ o).hom.comp (spherePinch o)).comp (sphereCube o)) =
      (GenLoop.transAt 0 idC GenLoop.const).val := by
    apply ContinuousMap.ext
    intro t
    change sphereWedgeProj₁ o (sphereMapOfGenLoop o (GenLoop.transAt 0 c1 c2) (sphereCube o t)) =
      (GenLoop.transAt 0 idC GenLoop.const) t
    rw [sphereMapOfGenLoop_apply]
    simp only [GenLoop.transAt, GenLoop.coe_copy]
    split_ifs with h
    · exact hinl _
    · exact hinr _
  apply homotopic_of_sphereCube o
  rw [hcomp]
  have hclass : (⟦GenLoop.transAt 0 idC GenLoop.const⟧ : π_ 2 (EuclideanSphere 2) o) = ⟦idC⟧ := by
    let x : π_ 2 (EuclideanSphere 2) o := ⟦idC⟧
    have hm := (HomotopyGroup.mul_spec (i := 0) (p := GenLoop.const) (q := idC)).symm
    exact hm.trans (one_mul x)
  exact Quotient.exact hclass

private theorem proj₂_comp_spherePinch_homotopic (o : EuclideanSphere 2) :
    ((sphereWedgeProj₂ o).hom.comp (spherePinch o)).Homotopic
      (ContinuousMap.id (EuclideanSphere 2)) := by
  let base : sphereWedge o := sphereWedgeInl o o
  let hseam : sphereWedgeInr o o = base :=
    (ConcreteCategory.congr_hom (pushout.condition
      (f := TopCat.ofHom (ContinuousMap.const PUnit o))
      (g := TopCat.ofHom (ContinuousMap.const PUnit o))) PUnit.unit).symm
  let c1 : GenLoop (Fin 2) (sphereWedge o) base :=
    ⟨(sphereWedgeInl o).hom.comp (sphereCube o),
      fun _ ht => congrArg (sphereWedgeInl o) (sphereCube_boundary o ht)⟩
  let c2 : GenLoop (Fin 2) (sphereWedge o) base :=
    ⟨(sphereWedgeInr o).hom.comp (sphereCube o),
      fun _ ht => (congrArg (sphereWedgeInr o) (sphereCube_boundary o ht)).trans hseam⟩
  let idC : GenLoop (Fin 2) (EuclideanSphere 2) o :=
    ⟨sphereCube o, fun _ ht => sphereCube_boundary o ht⟩
  have hinl (y : EuclideanSphere 2) : sphereWedgeProj₂ o (sphereWedgeInl o y) = o :=
    ConcreteCategory.congr_hom (pushout.inl_desc (TopCat.ofHom (ContinuousMap.const _ o))
      (𝟙 (TopCat.of (EuclideanSphere 2))) _) y
  have hinr (y : EuclideanSphere 2) : sphereWedgeProj₂ o (sphereWedgeInr o y) = y :=
    ConcreteCategory.congr_hom (pushout.inr_desc (TopCat.ofHom (ContinuousMap.const _ o))
      (𝟙 (TopCat.of (EuclideanSphere 2))) _) y
  have hcomp : (((sphereWedgeProj₂ o).hom.comp (spherePinch o)).comp (sphereCube o)) =
      (GenLoop.transAt 0 GenLoop.const idC).val := by
    apply ContinuousMap.ext
    intro t
    change sphereWedgeProj₂ o (sphereMapOfGenLoop o (GenLoop.transAt 0 c1 c2) (sphereCube o t)) =
      (GenLoop.transAt 0 GenLoop.const idC) t
    rw [sphereMapOfGenLoop_apply]
    simp only [GenLoop.transAt, GenLoop.coe_copy]
    split_ifs with h
    · exact hinl _
    · exact hinr _
  apply homotopic_of_sphereCube o
  rw [hcomp]
  have hclass : (⟦GenLoop.transAt 0 GenLoop.const idC⟧ : π_ 2 (EuclideanSphere 2) o) = ⟦idC⟧ := by
    let x : π_ 2 (EuclideanSphere 2) o := ⟦idC⟧
    have hm := (HomotopyGroup.mul_spec (i := 0) (p := idC) (q := GenLoop.const)).symm
    exact hm.trans (mul_one x)
  exact Quotient.exact hclass

/-- The equator pinch induces the diagonal sum `inl_* + inr_*` in positive singular homology. -/
private theorem singularHomology_map_spherePinch (o : EuclideanSphere 2)
    (R : AddCommGrpCat.{0}) {m : ℕ} (hm : m ≠ 0) :
    (H R m).map (TopCat.ofHom (spherePinch o)) =
      (H R m).map (sphereWedgeInl o) + (H R m).map (sphereWedgeInr o) := by
  apply sphereWedge_proj_jointly_injective o R m
  · rw [← (H R m).map_comp, Preadditive.add_comp, ← (H R m).map_comp, ← (H R m).map_comp]
    have h1 : sphereWedgeInl o ≫ sphereWedgeProj₁ o = 𝟙 _ := pushout.inl_desc _ _ _
    have h2 : sphereWedgeInr o ≫ sphereWedgeProj₁ o =
        TopCat.ofHom (ContinuousMap.const (TopCat.of (EuclideanSphere 2)) o) :=
      pushout.inr_desc _ _ _
    rw [h1, h2, (H R m).map_id,
      singularHomology_map_const_eq_zero (TopCat.of (EuclideanSphere 2))
        (TopCat.of (EuclideanSphere 2)) o R hm, add_zero]
    exact (singularHomology_map_eq_of_homotopic
      (f := TopCat.ofHom (spherePinch o) ≫ sphereWedgeProj₁ o)
      (g := 𝟙 _) (proj₁_comp_spherePinch_homotopic o) R m).trans ((H R m).map_id _)
  · rw [← (H R m).map_comp, Preadditive.add_comp, ← (H R m).map_comp, ← (H R m).map_comp]
    have h1 : sphereWedgeInl o ≫ sphereWedgeProj₂ o =
        TopCat.ofHom (ContinuousMap.const (TopCat.of (EuclideanSphere 2)) o) :=
      pushout.inl_desc _ _ _
    have h2 : sphereWedgeInr o ≫ sphereWedgeProj₂ o = 𝟙 _ := pushout.inr_desc _ _ _
    rw [h1, h2, (H R m).map_id,
      singularHomology_map_const_eq_zero (TopCat.of (EuclideanSphere 2))
        (TopCat.of (EuclideanSphere 2)) o R hm, zero_add]
    exact (singularHomology_map_eq_of_homotopic
      (f := TopCat.ofHom (spherePinch o) ≫ sphereWedgeProj₂ o)
      (g := 𝟙 _) (proj₂_comp_spherePinch_homotopic o) R m).trans ((H R m).map_id _)

/-- Exact action of the literal based `SpherePower.powerMap o k` on positive-degree singular
homology: multiplication by `k` for every pole `o`, exponent `k : ℕ`, positive degree `m ≠ 0`,
and small abelian group `R`. -/
theorem singularHomology_map_powerMap (o : EuclideanSphere 2) (k : ℕ)
    (R : AddCommGrpCat.{0}) {m : ℕ} (hm : m ≠ 0) :
    ((singularHomologyFunctor AddCommGrpCat.{0} m).obj R).map (TopCat.ofHom (powerMap o k)) =
      k • 𝟙 (((singularHomologyFunctor AddCommGrpCat.{0} m).obj R).obj
        (TopCat.of (EuclideanSphere 2))) := by
  induction k with
  | zero =>
    have h0 : powerMap o 0 = ContinuousMap.const (EuclideanSphere 2) o := by
      apply ContinuousMap.ext
      intro x
      obtain ⟨t, rfl⟩ := sphereCube_surjective o x
      exact sphereMapOfGenLoop_apply o _ t
    rw [h0, zero_nsmul]
    exact singularHomology_map_const_eq_zero (TopCat.of (EuclideanSphere 2))
      (TopCat.of (EuclideanSphere 2)) o R hm
  | succ k ih =>
    let fold : sphereWedge o ⟶ TopCat.of (EuclideanSphere 2) :=
      pushout.desc (𝟙 (TopCat.of (EuclideanSphere 2))) (TopCat.ofHom (powerMap o k)) (by
        apply TopCat.ext
        intro _
        exact (powerMap_pole o k).symm)
    have hfold_inl (y : EuclideanSphere 2) : fold (sphereWedgeInl o y) = y :=
      ConcreteCategory.congr_hom (pushout.inl_desc (𝟙 (TopCat.of (EuclideanSphere 2)))
        (TopCat.ofHom (powerMap o k)) _) y
    have hfold_inr (y : EuclideanSphere 2) : fold (sphereWedgeInr o y) = powerMap o k y :=
      ConcreteCategory.congr_hom (pushout.inr_desc (𝟙 (TopCat.of (EuclideanSphere 2)))
        (TopCat.ofHom (powerMap o k)) _) y
    have hfac : TopCat.ofHom (powerMap o (k + 1)) =
        TopCat.ofHom (spherePinch o) ≫ fold := by
      apply TopCat.ext
      intro x
      obtain ⟨t, rfl⟩ := sphereCube_surjective o x
      change sphereMapOfGenLoop o (GenLoop.transAt 0 (identityCube o)
          (powerLoop (identityCube o) k)) (sphereCube o t) =
        fold (sphereMapOfGenLoop o _ (sphereCube o t))
      rw [sphereMapOfGenLoop_apply, sphereMapOfGenLoop_apply]
      simp only [GenLoop.transAt, GenLoop.coe_copy]
      split_ifs with h
      · exact (hfold_inl _).symm
      · exact (sphereMapOfGenLoop_apply o _ _).symm.trans (hfold_inr _).symm
    rw [hfac, (H R m).map_comp, singularHomology_map_spherePinch o R hm, Preadditive.add_comp,
      ← (H R m).map_comp, ← (H R m).map_comp]
    have hl : sphereWedgeInl o ≫ fold = 𝟙 _ := pushout.inl_desc _ _ _
    have hr : sphereWedgeInr o ≫ fold = TopCat.ofHom (powerMap o k) := pushout.inr_desc _ _ _
    rw [hl, hr, (H R m).map_id, ih, succ_nsmul]
    exact add_comm _ _

/-- Action of `SpherePower.powerMap o k` on degree-0 singular homology: the identity on
`H₀(S²; R)` for every pole `o`, exponent `k : ℕ`, and small abelian group `R`. -/
theorem singularHomology_map_powerMap_zero_deg (o : EuclideanSphere 2) (k : ℕ)
    (R : AddCommGrpCat.{0}) :
    ((singularHomologyFunctor AddCommGrpCat.{0} 0).obj R).map (TopCat.ofHom (powerMap o k)) =
      𝟙 (((singularHomologyFunctor AddCommGrpCat.{0} 0).obj R).obj
        (TopCat.of (EuclideanSphere 2))) := by
  have hε : IsIso (TopCat.singularHomology₀ε (TopCat.of (EuclideanSphere 2)) R) := inferInstance
  apply (cancel_mono (TopCat.singularHomology₀ε (TopCat.of (EuclideanSphere 2)) R)).1
  rw [Category.id_comp]
  exact sSet_homologyMap_comp_homology₀ε (TopCat.toSSet.map (TopCat.ofHom (powerMap o k))) R

end SpherePower

end

end HigherToposTheory
