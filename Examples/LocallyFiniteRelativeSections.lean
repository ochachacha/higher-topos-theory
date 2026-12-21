module

import HigherToposTheory.Chapter7.LocallyFiniteRelativeSections
import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex

/-!
In HTT 7.1.5.2, condition (∗) is imposed simplex by simplex. Two supported
edges can share a vertex where their outer coordinate supports accumulate.
The open assigned to the pair of outer labels can forbid that intersection.
-/

open CategoryTheory Convexity HigherToposTheory.RelativeMappingSpace Opposite SSet Set
open TopologicalSpace Topology
open scoped Simplicial unitInterval

namespace HigherToposTheory.Examples.LocallyFiniteRelativeSections

open RelativeRealization RelativeRealization.SupportOpens

noncomputable section

local instance : TopologicalSpace (Fin 2) := ⊥
local instance : DiscreteTopology (Fin 2) := ⟨rfl⟩

private abbrev Y := TopCat.of (Fin 2)

private abbrev p : Over Y := Over.mk (𝟙 Y)

private def U : SupportOpens Y (Fin 3) where
  opens s := if 1 ∈ s ∧ 2 ∈ s then ⊥ else ⊤
  basic s := by
    split
    · exact empty_mem_paracompactOpenBasis
    · exact univ_mem_paracompactOpenBasis
  antitone := by
    intro s t h
    by_cases hs : (1 : Fin 3) ∈ s ∧ (2 : Fin 3) ∈ s
    · have ht : (1 : Fin 3) ∈ t ∧ (2 : Fin 3) ∈ t := ⟨h hs.1, h hs.2⟩
      dsimp
      rw [ite_eq_left hs, ite_eq_left ht]
    · simpa only [ite_eq_right hs] using (le_top :
        (if (1 : Fin 3) ∈ t ∧ (2 : Fin 3) ∈ t then ⊥ else ⊤ : Opens Y) ≤ ⊤)
  empty := by simp

private abbrev K := (U.locallyFiniteSections p).toSSet

private abbrev O : BasicOpens Y := ⟨⊤, univ_mem_paracompactOpenBasis⟩

private def wingLabels (i : Fin 2) : Fin 2 →o Fin 3 :=
  ⟨fun j ↦ if j = 0 then 0 else i.succ, by
    intro j k h
    fin_cases j <;> fin_cases k <;> simp_all⟩

private theorem wingLabels_injective (i : Fin 2) : Function.Injective (wingLabels i) := by
  intro j k h
  fin_cases j <;> fin_cases k
  · rfl
  · change (0 : Fin 3) = i.succ at h
    exact (Fin.succ_ne_zero i h.symm).elim
  · change i.succ = (0 : Fin 3) at h
    exact (Fin.succ_ne_zero i h).elim
  · rfl

private def wingCell (i : Fin 2) :
    (U.presheaf.obj (op O)).obj (op ⦋1⦌) := by
  let a := (orderedSimplexEquiv ⦋1⦌).symm (wingLabels i)
  have ha : labels a = {0, i.succ} := by
    ext v
    change (v ∈ Finset.univ.image (orderedSimplexEquiv ⦋1⦌ a)) ↔ _
    rw [Equiv.apply_symm_apply]
    rw [Finset.mem_image]
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  refine ⟨a, ?_⟩
  change ⊤ ≤ U.opens (labels a)
  rw [ha]
  fin_cases i <;> simp [U]

private def wingFamily (i : Fin 2) : Family p U.realization (StdSimplex ℝ (Fin 2)) := by
  let k : C(Y × StdSimplex ℝ (Fin 2), O.1 × StdSimplex ℝ (Fin 2)) :=
    ⟨fun z ↦ (⟨z.1, trivial⟩, z.2),
      (continuous_fst.subtype_mk _).prodMk continuous_snd⟩
  exact ⟨(ι U.presheaf O _ (wingCell i)).comp k,
    fun z ↦ base_ι U.presheaf O _ (wingCell i) (k z)⟩

private theorem wing_weights (i : Fin 2) (z : Y × StdSimplex ℝ (Fin 2)) :
    U.weights ((wingFamily i).val z) = z.2.map (wingLabels i) := by
  change U.weights (ι U.presheaf O _ (wingCell i) (⟨z.1, trivial⟩, z.2)) = _
  rw [weights_ι]
  simp [wingCell]

private theorem wing_hasSupportNeighborhoods (i : Fin 2) :
    U.HasSupportNeighborhoods (fun (z : Y × StdSimplex ℝ (Fin 2)) ↦ z.1)
      (fun v ↦ U.coordinate p (wingFamily i) v) := by
  let W : Fin 3 → Opens (Y × StdSimplex ℝ (Fin 2)) :=
    fun v ↦ if v = 0 ∨ v = i.succ then ⊤ else ⊥
  refine ⟨W, locallyFinite_of_finite _, ?_, ?_⟩
  · intro v
    by_cases hv : v = 0 ∨ v = i.succ
    · simp [W, hv]
    · have hw : ⇑(U.coordinate p (wingFamily i) v) = 0 := by
        funext z
        rw [coordinate_apply, wing_weights]
        apply Finsupp.mapDomain_of_notMem_range
        rintro ⟨j, rfl⟩
        exact hv (by
          fin_cases j
          · exact Or.inl rfl
          · exact Or.inr rfl)
      change tsupport (⇑(U.coordinate p (wingFamily i) v)) ⊆ _
      rw [hw, tsupport_zero]
      exact empty_subset _
  · intro s z hz
    by_cases hs : (1 : Fin 3) ∈ s ∧ (2 : Fin 3) ∈ s
    · fin_cases i
      · have h := mem_iInter₂.1 hz 2 hs.2
        change z ∈ W 2 at h
        simp [W] at h
      · have h := mem_iInter₂.1 hz 1 hs.1
        change z ∈ W 1 at h
        simp [W] at h
    · change z.1 ∈ U.opens s
      simp [U, hs]

private def wingSimplex (i : Fin 2) : K _⦋1⦌ :=
  ⟨(simplexEquiv p U.realization ⦋1⦌).symm (wingFamily i), by
    change U.HasSupportNeighborhoods (fun z ↦ p.hom z.1)
      (fun v ↦ U.coordinate p ((simplexEquiv p U.realization ⦋1⦌)
        ((simplexEquiv p U.realization ⦋1⦌).symm (wingFamily i))) v)
    rw [Equiv.apply_symm_apply]
    exact wing_hasSupportNeighborhoods i⟩

private def wing (i : Fin 2) : Δ[1] ⟶ K := yonedaEquiv.symm (wingSimplex i)

private theorem map_single_first (j : Fin 3) (hj : j ≠ 0) :
    (StdSimplex.single (R := ℝ) (0 : Fin 2)).map (SimplexCategory.δ j).toOrderHom =
      StdSimplex.single (0 : Fin 3) := by
  rw [StdSimplex.map_single]
  fin_cases j <;> simp_all <;> rfl

private def centerCell : (U.presheaf.obj (op O)).obj (op ⦋0⦌) := by
  refine ⟨(orderedSimplexEquiv ⦋0⦌).symm (OrderHom.const _ 0), ?_⟩
  change ⊤ ≤ U.opens (labels ((orderedSimplexEquiv ⦋0⦌).symm (OrderHom.const _ 0)))
  simp [U, labels]

private theorem wing_vertex (x : Y) (i : Fin 2) :
    (wingFamily i).val (x, StdSimplex.single 0) =
      ι U.presheaf O ⦋0⦌ centerCell (⟨x, trivial⟩, StdSimplex.single 0) := by
  let d : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ (1 : Fin 2)
  have hd : (StdSimplex.single (R := ℝ) (0 : Fin 1)).map d.toOrderHom =
      StdSimplex.single (0 : Fin 2) := by
    rw [StdSimplex.map_single]
    rfl
  change ι U.presheaf O _ (wingCell i) (⟨x, trivial⟩, StdSimplex.single 0) = _
  rw [← hd, ← ι_simplex U.presheaf O d (wingCell i)]
  congr 1
  apply congrArg (ι U.presheaf O ⦋0⦌)
  apply Subtype.ext
  rw [presheaf_obj_map_val]
  apply (orderedSimplexEquiv ⦋0⦌).injective
  ext j
  let : Subsingleton (Fin (⦋0⦌.len + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  rw [orderedSimplexEquiv_map]
  simp only [wingCell, centerCell, Equiv.apply_symm_apply]
  rfl

private theorem wings_agree :
    stdSimplex.δ (1 : Fin 2) ≫ wing 0 = stdSimplex.δ (1 : Fin 2) ≫ wing 1 := by
  apply yonedaEquiv.injective
  change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ wing 0) =
    SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ wing 1)
  rw [← SSet.yonedaEquiv_naturality, ← SSet.yonedaEquiv_naturality]
  simp only [wing, Equiv.apply_symm_apply]
  apply Subtype.ext
  apply (simplexEquiv p U.realization ⦋0⦌).injective
  apply Subtype.ext
  ext z
  change (simplexEquiv p U.realization ⦋0⦌
    ((U.sections p).map (SimplexCategory.δ (1 : Fin 2)).op (wingSimplex 0).val)).val z =
      (simplexEquiv p U.realization ⦋0⦌
        ((U.sections p).map (SimplexCategory.δ (1 : Fin 2)).op (wingSimplex 1).val)).val z
  rw [simplexEquiv_map, simplexEquiv_map]
  change ((simplexEquiv p U.realization ⦋1⦌) ((simplexEquiv p U.realization ⦋1⦌).symm _)).val _ =
    ((simplexEquiv p U.realization ⦋1⦌) ((simplexEquiv p U.realization ⦋1⦌).symm _)).val _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hz : z.2 = StdSimplex.single (0 : Fin 1) := Subsingleton.elim _ _
  rw [hz, StdSimplex.map_single]
  exact (wing_vertex z.1 0).trans (wing_vertex z.1 1).symm

private def wingHorn : (Λ[2, 0] : SSet) ⟶ K :=
  horn₂₀.isPushout.desc (wing 0) (wing 1) wings_agree

private theorem zero_mem_closure_nonzero :
    (0 : I) ∈ closure (Set.ofPred fun r : I ↦ r.val ≠ 0) := by
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  change (0 : ℝ) ∈ closure (Subtype.val '' (Set.ofPred fun r : I ↦ r.val ≠ 0))
  apply closure_mono (s := Ioc (0 : ℝ) 1) ?_ (by
    rw [closure_Ioc zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩)
  intro r hr
  exact ⟨⟨r, hr.1.le, hr.2⟩, hr.1.ne', rfl⟩

private theorem wing_outer_support (x : Y) (i : Fin 2) :
    (x, StdSimplex.single 0) ∈ tsupport (U.coordinate p (wingFamily i) i.succ) := by
  let path : I → Y × StdSimplex ℝ (Fin 2) := fun r ↦ (x, StdSimplex.homeomorphI.symm r)
  have hp : Continuous path := continuous_const.prodMk StdSimplex.homeomorphI.symm.continuous
  have hzero : path 0 = (x, StdSimplex.single 0) := by simp [path]
  rw [← hzero]
  apply tsupport_comp_subset_preimage (⇑(U.coordinate p (wingFamily i) i.succ)) hp
  apply closure_mono _ zero_mem_closure_nonzero
  intro r hr
  change U.coordinate p (wingFamily i) i.succ (path r) ≠ 0
  rw [coordinate_apply, wing_weights]
  change ((StdSimplex.homeomorphI.symm r).weights.mapDomain (wingLabels i)) (wingLabels i 1) ≠ 0
  rw [Finsupp.mapDomain_apply_of_injective (wingLabels_injective i)]
  have h := StdSimplex.homeomorphI_apply_coe (StdSimplex.homeomorphI.symm r)
  rw [Homeomorph.apply_symm_apply] at h
  exact h ▸ hr

/-- A family containing both wings at a common vertex cannot have one
compatible neighborhood family on its parameter. -/
private theorem no_global_support_neighborhoods {T : Type*} [TopologicalSpace T]
    (g : Family p U.realization T) (z : Y × T)
    (k : Fin 2 → C(Y × StdSimplex ℝ (Fin 2), Y × T))
    (hzero : ∀ i, k i (0, StdSimplex.single 0) = z)
    (hwing : ∀ i a, g.val (k i a) = (wingFamily i).val a) :
    ¬ U.HasSupportNeighborhoods (fun (a : Y × T) ↦ a.1) (fun v ↦ U.coordinate p g v) := by
  intro hg
  have hsupport (i : Fin 2) : z ∈ tsupport (U.coordinate p g i.succ) := by
    have he : ⇑(U.coordinate p (wingFamily i) i.succ) =
        (⇑(U.coordinate p g i.succ)) ∘ k i := by
      funext a
      simp only [Function.comp_apply, coordinate_apply, hwing i a]
    have hs := wing_outer_support (0 : Y) i
    rw [he] at hs
    have ht := tsupport_comp_subset_preimage (⇑(U.coordinate p g i.succ)) (k i).continuous hs
    change k i (0, StdSimplex.single 0) ∈ tsupport (U.coordinate p g i.succ) at ht
    rwa [hzero] at ht
  have hbad := hg.closed_support_intersection ({1, 2} : Finset (Fin 3)) (a := z) (by
    refine mem_iInter₂.2 fun v hv ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hsupport 0
    · exact hsupport 1)
  simp [U] at hbad

private theorem wingHorn_no_filler :
    ¬ ∃ f : Δ[2] ⟶ K, (Λ[2, 0] : (Δ[2] : SSet).Subcomplex).ι ≫ f = wingHorn := by
  rintro ⟨f, hf⟩
  let g := simplexEquiv p U.realization ⦋2⦌ (yonedaEquiv f).val
  let j (i : Fin 2) : Fin 3 := if i = 0 then 2 else 1
  have hface (i : Fin 2) : stdSimplex.δ (j i) ≫ f = wing i := by
    fin_cases i
    · change stdSimplex.δ (2 : Fin 3) ≫ f = wing 0
      rw [← horn.ι_ι 0 2 (by decide), Category.assoc, hf]
      exact horn₂₀.isPushout.inl_desc ..
    · change stdSimplex.δ (1 : Fin 3) ≫ f = wing 1
      rw [← horn.ι_ι 0 1 (by decide), Category.assoc, hf]
      exact horn₂₀.isPushout.inr_desc ..
  let k (i : Fin 2) : C(Y × StdSimplex ℝ (Fin 2), Y × StdSimplex ℝ (Fin 3)) :=
    (ContinuousMap.id _).prodMap ⟨_, StdSimplex.continuous_map ℝ (SimplexCategory.δ (j i)).toOrderHom⟩
  refine no_global_support_neighborhoods g (0, StdSimplex.single 0) k ?_ ?_
    (yonedaEquiv f).property
  · intro i
    have hj : j i ≠ 0 := by fin_cases i <;> decide
    exact Prod.ext rfl (map_single_first (j i) hj)
  · intro i a
    have hh := congrArg (fun f : Δ[1] ⟶ K ↦ (yonedaEquiv f).val) (hface i)
    change (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (j i)) ≫ f)).val =
      (SSet.yonedaEquiv (wing i)).val at hh
    rw [← SSet.yonedaEquiv_naturality] at hh
    change (U.sections p).map (SimplexCategory.δ (j i)).op (yonedaEquiv f).val =
      (yonedaEquiv (wing i)).val at hh
    simp only [wing, Equiv.apply_symm_apply, wingSimplex] at hh
    have he := simplexEquiv_map p U.realization (SimplexCategory.δ (j i)) (yonedaEquiv f).val a
    rw [hh, Equiv.apply_symm_apply] at he
    exact he.symm

/-- The literal subset fails to be Kan even with a two-point discrete
paracompact base, the identity source map, and three ordered labels. -/
theorem not_kanComplex : ¬ KanComplex K := by
  intro h
  let : KanComplex K := h
  obtain ⟨f, hf⟩ := KanComplex.hornFilling wingHorn
  exact wingHorn_no_filler ⟨f, hf.symm⟩

private def hornEdge (i : Fin 2) : Δ[1] ⟶ Λ[2, 0] :=
  if i = 0 then horn₂₀.ι₀₁ else horn₂₀.ι₀₂

private theorem hornEdge_comp (i : Fin 2) : hornEdge i ≫ wingHorn = wing i := by
  fin_cases i
  · exact horn₂₀.isPushout.inl_desc ..
  · exact horn₂₀.isPushout.inr_desc ..

private theorem hornEdge_realization_zero :
    realizationPoint (SSet.yonedaEquiv (hornEdge 0)) (StdSimplex.single 0) =
      realizationPoint (SSet.yonedaEquiv (hornEdge 1)) (StdSimplex.single 0) := by
  let d : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ (1 : Fin 2)
  have hd (i : Fin 2) :
      realizationPoint (SSet.yonedaEquiv (stdSimplex.map d ≫ hornEdge i))
          (StdSimplex.single 0) =
        realizationPoint (SSet.yonedaEquiv (hornEdge i)) (StdSimplex.single 0) := by
    rw [← SSet.yonedaEquiv_naturality, realizationPoint_map, StdSimplex.map_single]
    rfl
  rw [← hd 0, ← hd 1]
  exact congrArg (fun f : Δ[0] ⟶ Λ[2, 0] ↦
    realizationPoint (SSet.yonedaEquiv f) (StdSimplex.single 0)) horn₂₀.isPushout.w

/-- A map from a finite horn into the literal subset can fail the global
closed-support test on the realization of the horn. -/
theorem hornFamily_no_global_witness :
    ¬ U.HasSupportNeighborhoods (fun z ↦ p.hom z.1)
      (fun v ↦ U.coordinate p
        (finiteFamilyEquiv p U.realization (Λ[2, 0] : SSet)
          (wingHorn ≫ (U.locallyFiniteSections p).ι)) v) := by
  let H : SSet := Λ[2, 0]
  let f : H ⟶ U.sections p := wingHorn ≫ (U.locallyFiniteSections p).ι
  let g := finiteFamilyEquiv p U.realization H f
  let z : Y × |H| := (0, realizationPoint (SSet.yonedaEquiv (hornEdge 0)) (StdSimplex.single 0))
  let k (i : Fin 2) : C(Y × StdSimplex ℝ (Fin 2), Y × |H|) :=
    (ContinuousMap.id _).prodMap
      ⟨_, continuous_realizationPoint (SSet.yonedaEquiv (hornEdge i))⟩
  refine no_global_support_neighborhoods g z k ?_ ?_
  · intro i
    fin_cases i
    · rfl
    · exact Prod.ext rfl hornEdge_realization_zero.symm
  · intro i a
    have ha : f.app _ (SSet.yonedaEquiv (hornEdge i)) = (wingSimplex i).val := by
      rw [← SSet.yonedaEquiv_comp]
      change (SSet.yonedaEquiv (hornEdge i ≫ wingHorn ≫ (U.locallyFiniteSections p).ι)) = _
      rw [← Category.assoc, hornEdge_comp, SSet.yonedaEquiv_comp]
      simp only [wing, Equiv.apply_symm_apply]
      rfl
    change g.val (a.1, realizationPoint (SSet.yonedaEquiv (hornEdge i)) a.2) = _
    rw [finiteFamilyEquiv_apply, ha]
    change ((simplexEquiv p U.realization ⦋1⦌)
      ((simplexEquiv p U.realization ⦋1⦌).symm (wingFamily i))).val a = _
    rw [Equiv.apply_symm_apply]

example : T2Space p.left := by change T2Space (Fin 2); infer_instance
example : ParacompactSpace p.left := by change ParacompactSpace (Fin 2); infer_instance
example : KanComplex (U.sections p) := sections_kanComplex p U.realization

end

end HigherToposTheory.Examples.LocallyFiniteRelativeSections
