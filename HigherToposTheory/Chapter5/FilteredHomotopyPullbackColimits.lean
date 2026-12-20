module

public import HigherToposTheory.Chapter5.FilteredGeometricWeakEquivalences
public import HigherToposTheory.Chapter5.FilteredFibrationalPullbacks
public import Mathlib.CategoryTheory.WithTerminal.Basic
public import HigherToposTheory.Chapter1.DiagramModelMorphismClasses
import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter2.SimplicialFactorizations
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
import HigherToposTheory.Chapter5.CompatibleKanFibrationReplacement
import LeanFormalizations.Quasicategories.FilteredColimitMonoLifting
import LeanFormalizations.Quasicategories.KanPullbackCospans

/-!
# Filtered homotopy colimit cones and homotopy pullbacks

[HTT Lemma 5.4.5.6, pp. 437–438](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=455)
(April 2017). The comparison of a diagram on an ordinary right cone is induced
by its given arrows to the new terminal object. The projective expression uses
pointwise Kan fibrations and pointwise geometric weak equivalences. We verify
the fibrant-cospan and derived-colimit tests on the actual maps. A bundled
projective `ModelCategory (I ⥤ SSet)` with those classes would give the
corresponding model-category instance directly.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory

noncomputable section

variable {J : Type u} [SmallCategory J]

/-- The given cocone of a diagram on the ordinary category with a new terminal object. -/
@[expose] def withTerminalCocone (F : WithTerminal J ⥤ SSet.{u}) :
    Cocone (WithTerminal.incl ⋙ F) where
  pt := F.obj WithTerminal.star
  ι :=
    { app j := F.map (WithTerminal.homFrom j)
      naturality i j f := by
        change F.map (WithTerminal.incl.map f) ≫ F.map (WithTerminal.homFrom j) =
          F.map (WithTerminal.homFrom i) ≫ 𝟙 _
        rw [Category.comp_id, ← F.map_comp]
        rfl }

/-- The actual colimit of the restriction mapped to the given apex. -/
@[expose] def withTerminalComparison (F : WithTerminal J ⥤ SSet.{u}) :
    colimit (WithTerminal.incl ⋙ F) ⟶ F.obj WithTerminal.star :=
  colimit.desc _ (withTerminalCocone F)

@[reassoc (attr := simp)]
theorem ι_withTerminalComparison (F : WithTerminal J ⥤ SSet.{u}) (j : J) :
    colimit.ι (WithTerminal.incl ⋙ F) j ≫ withTerminalComparison F =
      F.map (WithTerminal.homFrom j) :=
  colimit.ι_desc _ _

/-- Naturality on the original cone legs, including the arrow at the apex. -/
@[reassoc]
theorem withTerminalComparison_naturality {F G : WithTerminal J ⥤ SSet.{u}} (η : F ⟶ G) :
    colimMap (Functor.whiskerLeft WithTerminal.incl η) ≫ withTerminalComparison G =
      withTerminalComparison F ≫ η.app WithTerminal.star := by
  apply colimit.hom_ext
  intro j
  rw [ι_colimMap_assoc, ι_withTerminalComparison, ι_withTerminalComparison_assoc]
  exact (η.naturality (WithTerminal.homFrom j)).symm

private theorem geometricWeakEquivalence_iff_of_comparison
    {A B A' B' : SSet.{u}} {f : A ⟶ B} {f' : A' ⟶ B'}
    {i : A ⟶ A'} {j : B ⟶ B'} (h : i ≫ f' = f ≫ j)
    (hi : simplicialGeometricWeakEquivalences i) (hj : simplicialGeometricWeakEquivalences j) :
    simplicialGeometricWeakEquivalences f ↔ simplicialGeometricWeakEquivalences f' := by
  simp only [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at hi hj ⊢
  have e := congrArg toKanHomotopyCategory.map h
  simp only [Functor.map_comp] at e
  rw [← isIso_comp_right_iff _ (toKanHomotopyCategory.map j), ← e,
    isIso_comp_left_iff]

/-- The original comparison is a weak equivalence exactly when the comparison
of a pointwise weakly equivalent cone is. -/
theorem withTerminalComparison_weakEquivalence_iff [IsFiltered J]
    {F G : WithTerminal J ⥤ SSet.{u}} (η : F ⟶ G)
    (hη : ∀ j, simplicialGeometricWeakEquivalences (η.app j)) :
    simplicialGeometricWeakEquivalences (withTerminalComparison F) ↔
      simplicialGeometricWeakEquivalences (withTerminalComparison G) :=
  geometricWeakEquivalence_iff_of_comparison (withTerminalComparison_naturality η)
    (simplicialGeometricWeakEquivalences_colimMap_of_filtered _
      (fun j ↦ hη (WithTerminal.of j))) (hη WithTerminal.star)

/-- Computing the homotopy colimit by a projectively cofibrant resolution uses
the composite on the left. Every pointwise weak-equivalence resolution gives
the same test, since the colimit of the resolution map is a weak equivalence. -/
theorem withTerminalComparison_weakEquivalence_iff_of_resolution [IsFiltered J]
    {F : WithTerminal J ⥤ SSet.{u}} {Q : J ⥤ SSet.{u}}
    (q : Q ⟶ WithTerminal.incl ⋙ F)
    (hq : (simplicialGeometricWeakEquivalences.functorCategory J) q) :
    simplicialGeometricWeakEquivalences (colimMap q ≫ withTerminalComparison F) ↔
      simplicialGeometricWeakEquivalences (withTerminalComparison F) := by
  have h := simplicialGeometricWeakEquivalences_colimMap_of_filtered q hq
  simp only [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at h ⊢
  rw [Functor.map_comp, isIso_comp_left_iff]

/-- The filtered colimit followed by Kan localization inverts the projective
weak-equivalence class. -/
theorem filteredColim_inverts_diagramGeometricWeakEquivalences [IsFiltered J] :
    (simplicialGeometricWeakEquivalences.functorCategory J).IsInvertedBy
      ((colim : (J ⥤ SSet.{u}) ⥤ SSet.{u}) ⋙ toKanHomotopyCategory) :=
  fun _ _ q hq ↦ isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences_colimMap_of_filtered q hq)

/-- The derived colimit comparison to the given apex tests the ordinary
comparison, with the actual derived comparison transformation followed by the
image of that cone map. -/
theorem withTerminalComparison_weakEquivalence_iff_derived [IsFiltered J]
    {D : Type v} [Category.{w} D] {L : (J ⥤ SSet.{u}) ⥤ D}
    [L.IsLocalization (simplicialGeometricWeakEquivalences.functorCategory J)]
    (H : D ⥤ KanHomotopyCategory.{u})
    (α : L ⋙ H ⟶ colim ⋙ toKanHomotopyCategory)
    [H.IsLeftDerivedFunctor α (simplicialGeometricWeakEquivalences.functorCategory J)]
    (F : WithTerminal J ⥤ SSet.{u}) :
    IsIso (α.app (WithTerminal.incl ⋙ F) ≫ toKanHomotopyCategory.map (withTerminalComparison F)) ↔
      simplicialGeometricWeakEquivalences (withTerminalComparison F) := by
  let := Functor.isIso_of_isLeftDerivedFunctor_of_inverts H α
    (filteredColim_inverts_diagramGeometricWeakEquivalences (J := J))
  rw [isIso_comp_left_iff, simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]

private theorem hasSimplicialHomotopyInverse_of_geometric {X Y : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) (h : simplicialGeometricWeakEquivalences f) :
    HasSimplicialHomotopyInverse f :=
  (isIso_toKanHomotopyCategory_map_iff_of_kan f).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).1 h)

private theorem geometric_of_hasSimplicialHomotopyInverse {X Y : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) (h : HasSimplicialHomotopyInverse f) :
    simplicialGeometricWeakEquivalences f :=
  (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).2
    ((isIso_toKanHomotopyCategory_map_iff_of_kan f).2 h)

private theorem geometric_of_iso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    simplicialGeometricWeakEquivalences f :=
  (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).2 inferInstance

/-- For a strict pullback of cone diagrams of Kan complexes along a pointwise
Kan fibration, the fourth comparison follows from the other three. -/
theorem withTerminalComparison_weakEquivalence_of_isPullback [IsFiltered J]
    {P A B S : WithTerminal J ⥤ SSet.{u}}
    {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S} (pb : IsPullback a b f g)
    (hA : ∀ j, (A.obj j).KanComplex) (hB : ∀ j, (B.obj j).KanComplex)
    (hS : ∀ j, (S.obj j).KanComplex) (hf : ∀ j, Fibration (f.app j))
    (hAc : simplicialGeometricWeakEquivalences (withTerminalComparison A))
    (hBc : simplicialGeometricWeakEquivalences (withTerminalComparison B))
    (hSc : simplicialGeometricWeakEquivalences (withTerminalComparison S)) :
    simplicialGeometricWeakEquivalences (withTerminalComparison P) := by
  let j := WithTerminal.star (C := J)
  let R := (Functor.whiskeringLeft J (WithTerminal J) SSet.{u}).obj WithTerminal.incl
  let pb₀ := isPullback_colimMap_of_filtered (pb.map R)
  let pb₁ := pb.map ((evaluation (WithTerminal J) SSet.{u}).obj j)
  let f₀ := colimMap (R.map f)
  let g₀ := colimMap (R.map g)
  let f₁ := f.app j
  let g₁ := g.app j
  have hfc : f₀ ≫ withTerminalComparison S = withTerminalComparison A ≫ f₁ :=
    withTerminalComparison_naturality f
  have hgc : g₀ ≫ withTerminalComparison S = withTerminalComparison B ≫ g₁ :=
    withTerminalComparison_naturality g
  let m := pullback.map f₀ g₀ f₁ g₁ (withTerminalComparison A) (withTerminalComparison B)
    (withTerminalComparison S) hfc hgc
  have hm : pb₀.isoPullback.hom ≫ m = withTerminalComparison P ≫ pb₁.isoPullback.hom := by
    apply pullback.hom_ext
    · simp only [m, Category.assoc, pullback.map, pullback.lift_fst]
      rw [← Category.assoc pb₀.isoPullback.hom,
        show pb₀.isoPullback.hom ≫ pullback.fst f₀ g₀ = colimMap (R.map a) from
          pb₀.isoPullback_hom_fst,
        show pb₁.isoPullback.hom ≫ pullback.fst f₁ g₁ = a.app j from pb₁.isoPullback_hom_fst]
      exact withTerminalComparison_naturality a
    · simp only [m, Category.assoc, pullback.map, pullback.lift_snd]
      rw [← Category.assoc pb₀.isoPullback.hom,
        show pb₀.isoPullback.hom ≫ pullback.snd f₀ g₀ = colimMap (R.map b) from
          pb₀.isoPullback_hom_snd,
        show pb₁.isoPullback.hom ≫ pullback.snd f₁ g₁ = b.app j from pb₁.isoPullback_hom_snd]
      exact withTerminalComparison_naturality b
  let := hA j
  let := hB j
  let := hS j
  let hA₀ : (colimit (WithTerminal.incl ⋙ A)).KanComplex :=
    kanComplex_colimit_of_filtered _ (fun i ↦ hA (.of i))
  let : (colimit (R.obj A)).KanComplex := hA₀
  let hB₀ : (colimit (WithTerminal.incl ⋙ B)).KanComplex :=
    kanComplex_colimit_of_filtered _ (fun i ↦ hB (.of i))
  let : (colimit (R.obj B)).KanComplex := hB₀
  let hS₀ : (colimit (WithTerminal.incl ⋙ S)).KanComplex :=
    kanComplex_colimit_of_filtered _ (fun i ↦ hS (.of i))
  let : (colimit (R.obj S)).KanComplex := hS₀
  let : Fibration f₀ := SSet.fibration_colimMap_of_filtered _ (fun i ↦ hf (.of i))
  let : Fibration f₁ := hf j
  let : Fibration (pullback.snd f₀ g₀) := kanFibration_pullback_snd f₀ g₀
  let : Fibration (pullback.snd f₁ g₁) := kanFibration_pullback_snd f₁ g₁
  let : (pullback f₀ g₀).KanComplex := isFibrant_of_fibration (pullback.snd f₀ g₀)
  let : (pullback f₁ g₁).KanComplex := isFibrant_of_fibration (pullback.snd f₁ g₁)
  apply (geometricWeakEquivalence_iff_of_comparison hm
    (geometric_of_iso pb₀.isoPullback.hom) (geometric_of_iso pb₁.isoPullback.hom)).2
  apply geometric_of_hasSimplicialHomotopyInverse
  exact hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
    (withTerminalComparison B) (withTerminalComparison A) (withTerminalComparison S)
    hgc.symm hfc.symm
    (hasSimplicialHomotopyInverse_of_geometric _ hBc)
    (hasSimplicialHomotopyInverse_of_geometric _ hAc)
    (hasSimplicialHomotopyInverse_of_geometric _ hSc)

section KanQuillen

local instance : CategoryWithWeakEquivalences SSet.{u} where
  weakEquivalences := simplicialGeometricWeakEquivalences

private theorem trivialCofibrations_eq_anodyne :
    trivialCofibrations SSet.{u} = anodyneExtensions := by
  ext X Y f
  exact (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences f).symm

private theorem trivialFibrations_eq_boundaryRlp :
    trivialFibrations SSet.{u} = SSet.modelCategoryQuillen.I.rlp := by
  rw [← rlp_monomorphisms]
  ext X Y f
  constructor
  · intro h
    obtain ⟨hf, hw⟩ := (mem_trivialFibrations_iff f).1 h
    exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration f).2
      ((weakEquivalence_iff f).1 hw)
  · intro h
    let : Fibration f := (SSet.modelCategoryQuillen.fibration_iff _).2
      (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ h)
    exact (mem_trivialFibrations_iff f).2 ⟨inferInstance, (weakEquivalence_iff f).2
      ((rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration f).1 h)⟩

/-- The Kan–Quillen model structure on simplicial sets with geometric weak
equivalences, assembled from the existing lifting and factorization theorems.
This supplies the base model for the Book's projective morphism classes. -/
@[instance_reducible] def simplicialGeometricModelCategory : ModelCategory SSet.{u} where
  cm2 := by
    change simplicialGeometricWeakEquivalences.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  cm3a := by
    change simplicialGeometricWeakEquivalences.IsStableUnderRetracts
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  cm4a i p _ _ hf := by
    have h : trivialCofibrations SSet i := mem_trivialCofibrations i
    rw [trivialCofibrations_eq_anodyne] at h
    exact h p ((modelCategoryQuillen.fibration_iff p).1 hf)
  cm4b i p hc _ _ := by
    have h : trivialFibrations SSet p := mem_trivialFibrations p
    rw [trivialFibrations_eq_boundaryRlp, ← rlp_monomorphisms] at h
    exact h i ((modelCategoryQuillen.cofibration_iff i).1 hc)
  cm5a := by
    rw [trivialCofibrations_eq_anodyne, SSet.anodyneExtensions_eq_llp_rlp,
      modelCategoryQuillen.fibrations_eq]
    infer_instance
  cm5b := by
    rw [trivialFibrations_eq_boundaryRlp, modelCategoryQuillen.cofibrations_eq]
    exact inferInstanceAs (HasFactorization (monomorphisms SSet.{u}) trivialKanFibrations)

end KanQuillen

/-- The projectively cofibrant resolution test uses the same weak-equivalence
class as the original comparison. Pointwise weak equivalence of the resolution
map suffices for this equality of tests. -/
theorem withTerminalComparison_weakEquivalence_iff_projectiveResolution [IsFiltered J]
    {F : WithTerminal J ⥤ SSet.{u}} {Q : J ⥤ SSet.{u}}
    (q : Q ⟶ WithTerminal.incl ⋙ F) :
    letI := simplicialGeometricModelCategory.{u}
    diagramWeakEquivalences J SSet.{u} q →
      (WeakEquivalence (colimMap q ≫ withTerminalComparison F) ↔
        WeakEquivalence (withTerminalComparison F)) := by
  intro hq
  simp only [weakEquivalence_iff]
  exact withTerminalComparison_weakEquivalence_iff_of_resolution q hq

section Diagram

variable {I : Type u} [SmallCategory I]
variable {P A B S : I ⥤ SSet.{u}} {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S}

/-- A weakly equivalent cospan of diagrams whose base is pointwise Kan and whose
legs are pointwise Kan fibrations. These are the fibrancy conditions for the
projective calculation of the homotopy pullback. -/
structure KanDiagramCospanReplacement (f : A ⟶ S) (g : B ⟶ S) where
  left : I ⥤ SSet.{u}
  right : I ⥤ SSet.{u}
  base : I ⥤ SSet.{u}
  leftLeg : left ⟶ base
  rightLeg : right ⟶ base
  leftUnit : A ⟶ left
  rightUnit : B ⟶ right
  baseUnit : S ⟶ base
  left_comm : leftUnit ≫ leftLeg = f ≫ baseUnit
  right_comm : rightUnit ≫ rightLeg = g ≫ baseUnit
  kan_base : ∀ i, (base.obj i).KanComplex
  fibration_left : ∀ i, Fibration (leftLeg.app i)
  fibration_right : ∀ i, Fibration (rightLeg.app i)
  weak_left : ∀ i, simplicialGeometricWeakEquivalences (leftUnit.app i)
  weak_right : ∀ i, simplicialGeometricWeakEquivalences (rightUnit.app i)
  weak_base : ∀ i, simplicialGeometricWeakEquivalences (baseUnit.app i)

namespace KanDiagramCospanReplacement

variable (D : KanDiagramCospanReplacement f g)

/-- The original square's induced map into the actual strict pullback of the
replacement cospan, as a map of diagrams. -/
@[expose] def gap (sq : CommSq a b f g) : P ⟶ pullback D.leftLeg D.rightLeg :=
  pullback.lift (a ≫ D.leftUnit) (b ≫ D.rightUnit)
    (by simp only [Category.assoc, D.left_comm, D.right_comm]; rw [← Category.assoc, sq.w, Category.assoc])

theorem kan_left (i : I) : (D.left.obj i).KanComplex := by
  let := D.kan_base i
  let := D.fibration_left i
  exact isFibrant_of_fibration (D.leftLeg.app i)

theorem kan_right (i : I) : (D.right.obj i).KanComplex := by
  let := D.kan_base i
  let := D.fibration_right i
  exact isFibrant_of_fibration (D.rightLeg.app i)

/-- A coherent replacement exists, with anodyne units at all three corners. -/
theorem exists_anodyne (f : A ⟶ S) (g : B ⟶ S) :
    ∃ D : KanDiagramCospanReplacement f g, ∀ i,
      anodyneExtensions (D.leftUnit.app i) ∧ anodyneExtensions (D.rightUnit.app i) ∧
        anodyneExtensions (D.baseUnit.app i) := by
  let K := filteredColimitKanReplacement.{u}
  let η := filteredColimitKanReplacementUnit.{u}
  have hK (F : I ⥤ SSet.{u}) (i : I) : ((F ⋙ K).obj i).KanComplex :=
    kanComplex_filteredColimitKanReplacement (F.obj i)
  obtain ⟨A', a', p, hp, hA⟩ :=
    exists_compatibleKanFibrationReplacement (Functor.whiskerRight f K) (hK A) (hK S)
  obtain ⟨B', b', q, hq, hB⟩ :=
    exists_compatibleKanFibrationReplacement (Functor.whiskerRight g K) (hK B) (hK S)
  have hη (F : I ⥤ SSet.{u}) (i : I) :
      anodyneExtensions ((Functor.whiskerLeft F η).app i) :=
    anodyneExtensions_filteredColimitKanReplacementUnit (F.obj i)
  have h₁ (i : I) : anodyneExtensions ((Functor.whiskerLeft A η ≫ a').app i) :=
    anodyneExtensions.comp_mem _ _ (hη A i) (hA i).2.1
  have h₂ (i : I) : anodyneExtensions ((Functor.whiskerLeft B η ≫ b').app i) :=
    anodyneExtensions.comp_mem _ _ (hη B i) (hB i).2.1
  refine ⟨{
    left := A'
    right := B'
    base := S ⋙ K
    leftLeg := p
    rightLeg := q
    leftUnit := Functor.whiskerLeft A η ≫ a'
    rightUnit := Functor.whiskerLeft B η ≫ b'
    baseUnit := Functor.whiskerLeft S η
    left_comm := ?_
    right_comm := ?_
    kan_base := hK S
    fibration_left := fun i ↦ (hA i).2.2.2
    fibration_right := fun i ↦ (hB i).2.2.2
    weak_left := fun i ↦ simplicialGeometricWeakEquivalences_of_anodyneExtensions (h₁ i)
    weak_right := fun i ↦ simplicialGeometricWeakEquivalences_of_anodyneExtensions (h₂ i)
    weak_base := fun i ↦ simplicialGeometricWeakEquivalences_of_anodyneExtensions (hη S i)
  }, fun i ↦ ⟨h₁ i, h₂ i, hη S i⟩⟩
  · rw [Category.assoc, hp]
    ext i : 2
    exact (η.naturality (f.app i)).symm
  · rw [Category.assoc, hq]
    ext i : 2
    exact (η.naturality (g.app i)).symm

/-- The legs and the map of the base to the terminal diagram are projective
fibrations for the geometric Kan–Quillen classes. -/
theorem projectiveFibrations (D : KanDiagramCospanReplacement f g) :
    letI := simplicialGeometricModelCategory.{u}
    HigherToposTheory.projectiveFibrations I SSet.{u} D.leftLeg ∧
      HigherToposTheory.projectiveFibrations I SSet.{u} D.rightLeg ∧
      HigherToposTheory.projectiveFibrations I SSet.{u} (terminal.from D.base) := by
  refine ⟨fun i ↦ (SSet.modelCategoryQuillen.fibration_iff _).1 (D.fibration_left i),
    fun i ↦ (SSet.modelCategoryQuillen.fibration_iff _).1 (D.fibration_right i), fun i ↦ ?_⟩
  let hT := IsTerminal.isTerminalObj ((evaluation I SSet.{u}).obj i) _ terminalIsTerminal
  exact (SSet.modelCategoryQuillen.fibration_iff _).1
    ((isFibrant_iff_of_isTerminal ((terminal.from D.base).app i) hT).1 (D.kan_base i))

private def gapAt (sq : CommSq a b f g) (i : I) :
    P.obj i ⟶ pullback (D.leftLeg.app i) (D.rightLeg.app i) :=
  pullback.lift (a.app i ≫ D.leftUnit.app i) (b.app i ≫ D.rightUnit.app i) (by
    simp only [Category.assoc, ← NatTrans.comp_app, D.left_comm, D.right_comm]
    rw [← Category.assoc, sq.w, Category.assoc])

private theorem weak_gap_iff (sq : CommSq a b f g) (i : I) :
    simplicialGeometricWeakEquivalences ((D.gap sq).app i) ↔
      simplicialGeometricWeakEquivalences (D.gapAt sq i) := by
  let pb := (IsPullback.of_hasPullback D.leftLeg D.rightLeg).map ((evaluation I SSet.{u}).obj i)
  have h : (D.gap sq).app i ≫ pb.isoPullback.hom = D.gapAt sq i := by
    apply pullback.hom_ext
    · rw [Category.assoc, show pb.isoPullback.hom ≫ pullback.fst _ _ =
        (pullback.fst D.leftLeg D.rightLeg).app i from pb.isoPullback_hom_fst]
      have e : D.gap sq ≫ pullback.fst D.leftLeg D.rightLeg = a ≫ D.leftUnit :=
        pullback.lift_fst _ _ _
      exact (congr_app e i).trans (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc, show pb.isoPullback.hom ≫ pullback.snd _ _ =
        (pullback.snd D.leftLeg D.rightLeg).app i from pb.isoPullback_hom_snd]
      have e : D.gap sq ≫ pullback.snd D.leftLeg D.rightLeg = b ≫ D.rightUnit :=
        pullback.lift_snd _ _ _
      exact (congr_app e i).trans (pullback.lift_snd _ _ _).symm
  exact geometricWeakEquivalence_iff_of_comparison (by rw [h, Category.id_comp])
    (geometric_of_iso (𝟙 _)) (geometric_of_iso pb.isoPullback.hom)

private theorem exists_weak_lift {X Y Z T : SSet.{u}} {i : X ⟶ Y} {j : X ⟶ Z}
    {p : Z ⟶ T} {q : Y ⟶ T} (sq : CommSq j i p q)
    (hi : anodyneExtensions i) (hwi : simplicialGeometricWeakEquivalences i)
    (hwj : simplicialGeometricWeakEquivalences j) (hp : Fibration p) :
    ∃ l : Y ⟶ Z, i ≫ l = j ∧ l ≫ p = q ∧ simplicialGeometricWeakEquivalences l := by
  let := hi p ((SSet.modelCategoryQuillen.fibration_iff p).1 hp)
  exact ⟨sq.lift, sq.fac_left, sq.fac_right,
    (geometricWeakEquivalence_iff_of_comparison (j := 𝟙 Z)
      (by rw [sq.fac_left, Category.comp_id]) hwi (geometric_of_iso (𝟙 Z))).1 hwj⟩

private theorem weak_gap_iff_of_anodyne (E : KanDiagramCospanReplacement f g)
    (sq : CommSq a b f g) (i : I) (hD : anodyneExtensions (D.leftUnit.app i) ∧
      anodyneExtensions (D.rightUnit.app i) ∧ anodyneExtensions (D.baseUnit.app i)) :
    simplicialGeometricWeakEquivalences ((D.gap sq).app i) ↔
      simplicialGeometricWeakEquivalences ((E.gap sq).app i) := by
  rw [D.weak_gap_iff sq i, E.weak_gap_iff sq i]
  let hS := E.kan_base i
  obtain ⟨z, hz, _, hwz⟩ := exists_weak_lift
    (show CommSq (E.baseUnit.app i) (D.baseUnit.app i) (terminal.from _) (terminal.from _) from
      ⟨Subsingleton.elim _ _⟩) hD.2.2 (D.weak_base i) (E.weak_base i) inferInstance
  have hs {V T U : I ⥤ SSet.{u}} (c : V ⟶ S) (d : V ⟶ T) (e : V ⟶ U)
      (p : T ⟶ D.base) (q : U ⟶ E.base)
      (hd : d ≫ p = c ≫ D.baseUnit) (he : e ≫ q = c ≫ E.baseUnit) :
      CommSq (e.app i) (d.app i) (q.app i) (p.app i ≫ z) := by
    constructor
    rw [← Category.assoc, ← NatTrans.comp_app d p, hd, NatTrans.comp_app, Category.assoc, hz,
      ← NatTrans.comp_app, he]
    rfl
  obtain ⟨x, hx, hxf, hwx⟩ := exists_weak_lift
    (hs f D.leftUnit E.leftUnit D.leftLeg E.leftLeg D.left_comm E.left_comm)
    hD.1 (D.weak_left i) (E.weak_left i) (E.fibration_left i)
  obtain ⟨y, hy, hyg, hwy⟩ := exists_weak_lift
    (hs g D.rightUnit E.rightUnit D.rightLeg E.rightLeg D.right_comm E.right_comm)
    hD.2.1 (D.weak_right i) (E.weak_right i) (E.fibration_right i)
  let m := pullback.map _ _ _ _ x y z hxf.symm hyg.symm
  have hm : D.gapAt sq i ≫ m = E.gapAt sq i := by
    apply pullback.hom_ext
    · simp only [m, gapAt, pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, hx]
    · simp only [m, gapAt, pullback.map, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, hy]
  let := D.kan_base i
  let := D.kan_left i
  let := D.kan_right i
  let := E.kan_left i
  let := E.kan_right i
  let := D.fibration_left i
  let := E.fibration_left i
  let := kanFibration_pullback_snd (D.leftLeg.app i) (D.rightLeg.app i)
  let := kanFibration_pullback_snd (E.leftLeg.app i) (E.rightLeg.app i)
  let := isFibrant_of_fibration (pullback.snd (D.leftLeg.app i) (D.rightLeg.app i))
  let := isFibrant_of_fibration (pullback.snd (E.leftLeg.app i) (E.rightLeg.app i))
  have hwm : simplicialGeometricWeakEquivalences m :=
    geometric_of_hasSimplicialHomotopyInverse _ (hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
      y x z hyg hxf (hasSimplicialHomotopyInverse_of_geometric _ hwy)
      (hasSimplicialHomotopyInverse_of_geometric _ hwx) (hasSimplicialHomotopyInverse_of_geometric _ hwz))
  exact geometricWeakEquivalence_iff_of_comparison (by rw [hm, Category.id_comp])
    (geometric_of_iso (𝟙 _)) hwm

end KanDiagramCospanReplacement

/-- The projective fibrant-cospan expression for a homotopy pullback. The comparison
is a weak equivalence of diagrams, tested at every object of the original index. -/
@[expose] def IsProjectiveKanHomotopyPullback (sq : CommSq a b f g) : Prop :=
  ∃ D : KanDiagramCospanReplacement f g,
    (simplicialGeometricWeakEquivalences.functorCategory I) (D.gap sq)

/-- Any projective fibrant cospan replacement tests the original square, using
the gap determined by the original two projections. -/
theorem isProjectiveKanHomotopyPullback_iff_gap (sq : CommSq a b f g)
    (E : KanDiagramCospanReplacement f g) :
    IsProjectiveKanHomotopyPullback sq ↔
      (simplicialGeometricWeakEquivalences.functorCategory I) (E.gap sq) := by
  refine ⟨?_, fun h ↦ ⟨E, h⟩⟩
  rintro ⟨D, hD⟩ i
  obtain ⟨R, hR⟩ := KanDiagramCospanReplacement.exists_anodyne f g
  exact (R.weak_gap_iff_of_anodyne E sq i (hR i)).1
    ((R.weak_gap_iff_of_anodyne D sq i (hR i)).2 (hD i))

/-- The test on the original gap in the Book's projective weak-equivalence class. -/
theorem isProjectiveKanHomotopyPullback_iff_diagramWeakEquivalence (sq : CommSq a b f g)
    (D : KanDiagramCospanReplacement f g) :
    letI := simplicialGeometricModelCategory.{u}
    IsProjectiveKanHomotopyPullback sq ↔ diagramWeakEquivalences I SSet.{u} (D.gap sq) :=
  isProjectiveKanHomotopyPullback_iff_gap sq D

/-- If a bundled projective model structure is supplied, its weak equivalence
test applies to the same gap. The class identification is the premise needed
to use the ambient `WeakEquivalence` instance on diagrams. -/
theorem isProjectiveKanHomotopyPullback_iff_modelWeakEquivalence
    [ModelCategory (I ⥤ SSet.{u})]
    (hW : weakEquivalences (I ⥤ SSet.{u}) =
      (letI := simplicialGeometricModelCategory.{u}; diagramWeakEquivalences I SSet.{u}))
    (sq : CommSq a b f g) (D : KanDiagramCospanReplacement f g) :
    IsProjectiveKanHomotopyPullback sq ↔ WeakEquivalence (D.gap sq) := by
  rw [weakEquivalence_iff, hW]
  exact isProjectiveKanHomotopyPullback_iff_diagramWeakEquivalence sq D

end Diagram

/-- HTT 5.4.5.6 in the projective fibrant-cospan expression. Each of the four
comparisons is formed directly from the given diagram, including its given apex. -/
theorem withTerminalComparison_weakEquivalence_of_homotopyPullback [IsFiltered J]
    {P A B S : WithTerminal J ⥤ SSet.{u}}
    {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S} (sq : CommSq a b f g)
    (hSq : IsProjectiveKanHomotopyPullback sq)
    (hA : simplicialGeometricWeakEquivalences (withTerminalComparison A))
    (hB : simplicialGeometricWeakEquivalences (withTerminalComparison B))
    (hS : simplicialGeometricWeakEquivalences (withTerminalComparison S)) :
    simplicialGeometricWeakEquivalences (withTerminalComparison P) := by
  obtain ⟨D, hD⟩ := hSq
  apply (withTerminalComparison_weakEquivalence_iff (D.gap sq) hD).2
  exact withTerminalComparison_weakEquivalence_of_isPullback
    (IsPullback.of_hasPullback D.leftLeg D.rightLeg) D.kan_left D.kan_right
    D.kan_base D.fibration_left
    ((withTerminalComparison_weakEquivalence_iff D.leftUnit D.weak_left).1 hA)
    ((withTerminalComparison_weakEquivalence_iff D.rightUnit D.weak_right).1 hB)
    ((withTerminalComparison_weakEquivalence_iff D.baseUnit D.weak_base).1 hS)

end

end HigherToposTheory
