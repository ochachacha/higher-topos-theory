module

public import HigherToposTheory.Chapter5.SliceAdjunction
import all HigherToposTheory.Chapter5.SliceAdjunction
public import HigherToposTheory.Chapter5.AdjunctionIntervalMappingProjection
public import HigherToposTheory.Chapter5.CocartesianParametrizedOvercategories
public import HigherToposTheory.Chapter5.ParametrizedFatOvercategoryBaseChange
public import HigherToposTheory.Chapter5.ArrowLimits
public import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter5.CocartesianCylinderComposition
import HigherToposTheory.Chapter3.CocartesianSliceExponentials
import LeanFormalizations.Quasicategories.CategoricalInverses
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import all HigherToposTheory.Chapter2.CategoricalEquivalenceComparison

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-!
# Adjoints on slices of diagrams

[HTT Lemma 5.2.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=372),
printed p. 354, with proof on pp. 358–359.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  MorphismProperty SSet
open LeanFormalizations.Quasicategories (arrowEndpoint curry_arrowEndpoint simplicialHomotopyOfCylinder
  leftAnodyneExtensions_simplicialJoinInl_point)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.DiagramSliceAdjunction

open IntervalCorrespondence (intervalFace)
open Chapter5.ArrowLimits (sJoin sJoinInl sJoinInr)

noncomputable section


/-- A choice of the mate of the supplied homotopy. The triangle specifies its
relation to the original homotopy and to the unit on the entire diagram. -/
structure Mate {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    (h : SSet.Homotopy (p₀ ≫ f) p₁) where
  triangle : K ⊗ (Δ[2] : SSet.{u}) ⟶ C
  unit : (K ◁ stdSimplex.δ (2 : Fin 3)) ≫ triangle = (p₀ ▷ (Δ[1] : SSet.{u})) ≫ η.h
  original : (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ triangle = h.h ≫ g

/-- The long edge of the mate triangle. -/
def Mate.hom {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    {η : AdjunctionUnitTransformation f g} {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    {h : SSet.Homotopy (p₀ ≫ f) p₁} (m : Mate η h) : K ⊗ (Δ[1] : SSet.{u}) ⟶ C :=
  (K ◁ stdSimplex.δ (1 : Fin 3)) ≫ m.triangle

@[reassoc]
private theorem face_whiskerRight {A B : SSet.{u}} (k : A ⟶ B) (i : Fin 2) :
    intervalFace A i ≫ (k ▷ (Δ[1] : SSet.{u})) = k ≫ intervalFace B i := by
  simp [intervalFace, lift_whiskerRight, comp_lift, SSet.comp_const]

private theorem initial_longFace (K : SSet.{u}) :
    intervalFace K 0 ≫ (K ◁ stdSimplex.δ (1 : Fin 3)) =
      intervalFace K 0 ≫ (K ◁ stdSimplex.δ (2 : Fin 3)) := by
  rw [intervalFace, lift_whiskerLeft, lift_whiskerLeft]
  congr 1

private theorem final_longFace (K : SSet.{u}) :
    intervalFace K 1 ≫ (K ◁ stdSimplex.δ (1 : Fin 3)) =
      intervalFace K 1 ≫ (K ◁ stdSimplex.δ (0 : Fin 3)) := by
  rw [intervalFace, lift_whiskerLeft, lift_whiskerLeft]
  congr 1

/-- The mate starts at the original source diagram. -/
@[reassoc]
theorem Mate.source {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    {η : AdjunctionUnitTransformation f g} {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    {h : SSet.Homotopy (p₀ ≫ f) p₁} (m : Mate η h) :
    intervalFace K 0 ≫ m.hom = p₀ := by
  rw [Mate.hom, ← Category.assoc, initial_longFace, Category.assoc, m.unit,
    ← Category.assoc, face_whiskerRight, Category.assoc]
  change p₀ ≫ (SSet.ι₀ ≫ η.h) = p₀
  rw [η.h₀, Category.comp_id]

/-- The mate ends at the original target diagram postcomposed by the right adjoint. -/
@[reassoc]
theorem Mate.target {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    {η : AdjunctionUnitTransformation f g} {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    {h : SSet.Homotopy (p₀ ≫ f) p₁} (m : Mate η h) :
    intervalFace K 1 ≫ m.hom = p₁ ≫ g := by
  rw [Mate.hom, ← Category.assoc, final_longFace, Category.assoc, m.original, ← Category.assoc]
  exact congrArg (· ≫ g) h.h₁

/-- The natural transformation given by the long edge of the mate triangle. -/
@[expose]
def Mate.transformation {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    {η : AdjunctionUnitTransformation f g} {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    {h : SSet.Homotopy (p₀ ≫ f) p₁} (m : Mate η h) :
    SSet.Homotopy p₀ (p₁ ≫ g) :=
  simplicialHomotopyOfCylinder m.hom m.source m.target

/-- The underlying cylinder of the mate transformation is the long face. -/
@[simp]
theorem Mate.transformation_h {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    {η : AdjunctionUnitTransformation f g} {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    {h : SSet.Homotopy (p₀ ≫ f) p₁} (m : Mate η h) : m.transformation.h = m.hom := by
  rfl

/-- A mate exists for the specified unit and the specified natural transformation. -/
theorem exists_mate {K C D : SSet.{u}} [C.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    (h : SSet.Homotopy (p₀ ≫ f) p₁) : Nonempty (Mate η h) := by
  let t := terminal.from C
  let : InnerFibration t := (quasicategory_iff_innerFibration C).1 inferInstance
  have hj : intervalFace K 1 ≫ ((p₀ ▷ (Δ[1] : SSet.{u})) ≫ η.h) = intervalFace K 0 ≫ (h.h ≫ g) := by
    rw [← Category.assoc, face_whiskerRight, Category.assoc, ← Category.assoc]
    change p₀ ≫ (SSet.ι₁ ≫ η.h) = (SSet.ι₀ ≫ h.h) ≫ g
    rw [η.h₁, h.h₀, Category.assoc]
  obtain ⟨T, _, h₂, h₀⟩ := IntervalCorrespondence.exists_triangleCylinder t (terminal.from _)
    ((p₀ ▷ (Δ[1] : SSet.{u})) ≫ η.h) (h.h ≫ g) hj (terminalIsTerminal.hom_ext _ _)
    (terminalIsTerminal.hom_ext _ _)
  exact ⟨⟨T, h₂, h₀⟩⟩

/-- The hypothesis that the source admits limits indexed by the original simplicial set. -/
abbrev HasDiagramLimits (K C : SSet.{u}) :=
  ∀ (p : K ⟶ C), ∃ c : sJoin (Δ[0] : SSet.{u}) K ⟶ C,
    sJoinInr (Δ[0] : SSet.{u}) K ≫ c = p ∧ IsLimitDiagram (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)

/-- A single cylinder extending the actual mate and giving limiting cones at
both endpoints. Its apex edge is the induced map of limits. -/
structure LimitingCylinder {K C : SSet.{u}} (b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C) where
  cylinder : sJoin (Δ[0] : SSet.{u}) K ⊗ (Δ[1] : SSet.{u}) ⟶ C
  diagram : (sJoinInr (Δ[0] : SSet.{u}) K ▷ (Δ[1] : SSet.{u})) ≫ cylinder = b
  isLimit : ∀ i : Fin 2,
    IsLimitDiagram (intervalFace (sJoin (Δ[0] : SSet.{u}) K) i ≫ cylinder : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)

/-- Pointwise limits in the arrow quasicategory extend the given map of diagrams
to one coherent map of limiting cones. -/
theorem exists_limitingCylinder {K C : SSet.{u}} [C.Quasicategory]
    (hLim : HasDiagramLimits K C) (b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C) : Nonempty (LimitingCylinder b) := by
  let toArrow {X : SSet.{u}} (w : X ⊗ (Δ[1] : SSet.{u}) ⟶ C) : X ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    curry ((β_ (Δ[1] : SSet.{u}) X).hom ≫ w)
  obtain ⟨q, hq, hq₀, hq₁, _⟩ :=
    Chapter5.ArrowLimits.exists_pointwiseLimitDiagram_arrow hLim (toArrow b)
  let v := (β_ (sJoin (Δ[0] : SSet.{u}) K) (Δ[1] : SSet.{u})).hom ≫ uncurry q
  refine ⟨⟨v, ?_, ?_⟩⟩
  · change (sJoinInr (Δ[0] : SSet.{u}) K ▷ (Δ[1] : SSet.{u})) ≫ (β_ (sJoin (Δ[0] : SSet.{u}) K) (Δ[1] : SSet.{u})).hom ≫ uncurry q = b
    rw [BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left, hq,
      uncurry_curry, SymmetricCategory.symmetry_assoc]
  · intro i
    have hi : toArrow v = q := by
      dsimp only [toArrow, v]
      rw [SymmetricCategory.symmetry_assoc, curry_uncurry]
    have hv : q ≫ arrowEndpoint C i = intervalFace (sJoin (Δ[0] : SSet.{u}) K) i ≫ v := by
      rw [← hi]
      dsimp only [toArrow]
      rw [curry_arrowEndpoint, ← Category.assoc]
      congr 1
    rw [← hv]
    fin_cases i
    · exact hq₀
    · exact hq₁


/-- Composition with the given diagram homotopy uses a section to the source
restriction, followed by the actual target restriction. -/
structure Postcomposition {K C : SSet.{u}} {p q : K ⟶ C} (h : SSet.Homotopy p q) where
  sectionMap : simplicialOvercategory p ⟶ simplicialOvercategory h.h
  section_source : sectionMap ≫ simplicialOvercategoryRestrict (intervalFace K 0) h.h₀ = 𝟙 _

/-- The map of the original join slices induced by the diagram homotopy. -/
def Postcomposition.functor {K C : SSet.{u}} {p q : K ⟶ C} {h : SSet.Homotopy p q}
    (t : Postcomposition h) : simplicialOvercategory p ⟶ simplicialOvercategory q :=
  t.sectionMap ≫ simplicialOvercategoryRestrict (intervalFace K 1) h.h₁

/-- Postcomposition changes the fixed diagram and preserves the cone's apex. -/
@[reassoc]
theorem Postcomposition.functor_projection {K C : SSet.{u}} {p q : K ⟶ C}
    {h : SSet.Homotopy p q} (t : Postcomposition h) :
    t.functor ≫ simplicialOvercategoryProjection q = simplicialOvercategoryProjection p := by
  have hs := congrArg (· ≫ simplicialOvercategoryProjection p) t.section_source
  rw [Category.assoc, simplicialOvercategoryRestrict_projection, Category.id_comp] at hs
  rw [Postcomposition.functor, Category.assoc, simplicialOvercategoryRestrict_projection, hs]

/-- There is a postcomposition functor for every actual diagram homotopy. -/
theorem exists_postcomposition {K C : SSet.{u}} [C.Quasicategory]
    {p q : K ⟶ C} (h : SSet.Homotopy p q) : Nonempty (Postcomposition h) := by
  have hr := Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
    (intervalFace K 0)
    (LeanFormalizations.Quasicategories.leftAnodyneExtensions_initialCylinderEndpoint K) h.h₀
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hr
  obtain ⟨s, hs⟩ := exists_section_of_rlp_monomorphisms hr
  exact ⟨⟨s, hs⟩⟩

private theorem restriction_comp {A B E C : SSet.{u}} {c : E ⟶ C} {b : B ⟶ C}
    {a : A ⟶ C} (i : A ⟶ B) (j : B ⟶ E) (hi : i ≫ b = a) (hj : j ≫ c = b) :
    simplicialOvercategoryRestrict j hj ≫ simplicialOvercategoryRestrict i hi =
      simplicialOvercategoryRestrict (i ≫ j) (by rw [Category.assoc, hj, hi]) := by
  let T := simplicialOvercategory c
  apply (simplicialOvercategoryHomEquiv a T).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_restrict]
  have h₁ := simplicialOvercategoryHomEquiv_restrict j hj (𝟙 T)
  have h₂ := simplicialOvercategoryHomEquiv_restrict (i ≫ j)
    (p := c) (r := a) (by rw [Category.assoc, hj, hi]) (𝟙 T)
  rw [Category.id_comp] at h₁ h₂
  rw [h₁, h₂, ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp]

/-- Postcomposing cones by a diagram cylinder commutes up to coherent homotopy
with restricting that cylinder along a map of indexing simplicial sets. -/
theorem Postcomposition.restrict_natural {A B C : SSet.{u}} [C.Quasicategory]
    (i : A ⟶ B) {a₀ a₁ : A ⟶ C} {b₀ b₁ : B ⟶ C}
    {a : SSet.Homotopy a₀ a₁} {b : SSet.Homotopy b₀ b₁}
    (hi : (i ▷ (Δ[1] : SSet.{u})) ≫ b.h = a.h)
    (h₀ : i ≫ b₀ = a₀) (h₁ : i ≫ b₁ = a₁)
    (t : Postcomposition b) (s : Postcomposition a) :
    AreHomotopic (t.functor ≫ simplicialOvercategoryRestrict i h₁)
      (simplicialOvercategoryRestrict i h₀ ≫ s.functor) := by
  let r := simplicialOvercategoryRestrict (i ▷ (Δ[1] : SSet.{u})) hi
  have hface (j : Fin 2) {ap : A ⟶ C} {bp : B ⟶ C}
      (ha : intervalFace A j ≫ a.h = ap) (hb : intervalFace B j ≫ b.h = bp)
      (hp : i ≫ bp = ap) :
      r ≫ simplicialOvercategoryRestrict (intervalFace A j) ha =
        simplicialOvercategoryRestrict (intervalFace B j) hb ≫ simplicialOvercategoryRestrict i hp := by
    dsimp only [r]
    rw [restriction_comp, restriction_comp]
    have congr_map {j₀ j₁ : A ⟶ B ⊗ (Δ[1] : SSet.{u})}
        (e : j₀ = j₁) (he₀ : j₀ ≫ b.h = ap) (he₁ : j₁ ≫ b.h = ap) :
        simplicialOvercategoryRestrict j₀ he₀ = simplicialOvercategoryRestrict j₁ he₁ := by
      subst j₁
      rfl
    exact congr_map (face_whiskerRight i j) _ _
  have hr0 := Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
    (intervalFace A 0)
    (LeanFormalizations.Quasicategories.leftAnodyneExtensions_initialCylinderEndpoint A) a.h₀
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hr0
  have ht : (t.sectionMap ≫ r) ≫ simplicialOvercategoryRestrict (intervalFace A 0) a.h₀ =
      simplicialOvercategoryRestrict i h₀ := by
    rw [Category.assoc, hface 0 a.h₀ b.h₀ h₀, ← Category.assoc, t.section_source, Category.id_comp]
  have hs : (simplicialOvercategoryRestrict i h₀ ≫ s.sectionMap) ≫
      simplicialOvercategoryRestrict (intervalFace A 0) a.h₀ = simplicialOvercategoryRestrict i h₀ := by
    rw [Category.assoc, s.section_source, Category.comp_id]
  obtain ⟨H, hH₀, hH₁, _⟩ := SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms hr0 ht hs
  have hf : t.functor ≫ simplicialOvercategoryRestrict i h₁ =
      (t.sectionMap ≫ r) ≫ simplicialOvercategoryRestrict (intervalFace A 1) a.h₁ := by
    rw [Postcomposition.functor, Category.assoc, ← hface 1 a.h₁ b.h₁ h₁, Category.assoc]
  let : (SSet.coherentIso.{u}).KanComplex := coherentIso_kanComplex
  let : (simplicialOvercategory a₁).Quasicategory := quasicategory_simplicialOvercategory a₁
  rw [hf, areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁]
  refine ⟨H ≫ simplicialOvercategoryRestrict (intervalFace A 1) a.h₁, ?_, ?_⟩
  · rw [← Category.assoc, hH₀]
  · rw [← Category.assoc, hH₁, Category.assoc]
    rfl

/-- The edge between the apices of the two limiting cones. -/
@[expose]
def LimitingCylinder.apexEdge {K C : SSet.{u}} {b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C}
    (l : LimitingCylinder b) : (Δ[1] : SSet.{u}) ⟶ C :=
  lift (stdSimplex.isTerminalObj₀.from _ ≫ sJoinInl (Δ[0] : SSet.{u}) K) (𝟙 (Δ[1] : SSet.{u})) ≫
    l.cylinder

/-- A comparison from a diagram slice to the arrow slice at its limiting apex,
using the two restrictions of the same limiting cone. -/
structure LimitSliceComparison {K C : SSet.{u}} {p : K ⟶ C} (c : sJoin (Δ[0] : SSet.{u}) K ⟶ C)
    (hc : sJoinInr (Δ[0] : SSet.{u}) K ≫ c = p) where
  liftCone : simplicialOvercategory p ⟶ simplicialOvercategory c
  section_spec : liftCone ≫ simplicialOvercategoryRestrict (sJoinInr (Δ[0] : SSet.{u}) K) hc = 𝟙 _
  equivalence : categoricalEquivalences
    (liftCone ≫ simplicialOvercategoryRestrict (sJoinInl (Δ[0] : SSet.{u}) K) rfl ≫
      SliceAdjunction.toArrowSlice (sJoinInl (Δ[0] : SSet.{u}) K ≫ c))

/-- The comparison functor sends cones to their arrows to the limiting apex. -/
def LimitSliceComparison.functor {K C : SSet.{u}} {p : K ⟶ C} {c : sJoin (Δ[0] : SSet.{u}) K ⟶ C}
    {hc : sJoinInr (Δ[0] : SSet.{u}) K ≫ c = p} (k : LimitSliceComparison c hc) :
    simplicialOvercategory p ⟶ SliceAdjunction.ArrowSlice (sJoinInl (Δ[0] : SSet.{u}) K ≫ c) :=
  k.liftCone ≫ simplicialOvercategoryRestrict (sJoinInl (Δ[0] : SSet.{u}) K) rfl ≫ SliceAdjunction.toArrowSlice _

/-- Both restrictions of a limiting cone induce equivalences. -/
theorem exists_limitSliceComparison {K C : SSet.{u}} [C.Quasicategory]
    {p : K ⟶ C} (c : sJoin (Δ[0] : SSet.{u}) K ⟶ C) (hc : sJoinInr (Δ[0] : SSet.{u}) K ≫ c = p)
    (hlim : IsLimitDiagram (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)) :
    Nonempty (LimitSliceComparison c hc) := by
  subst p
  have hr := (Chapter5.ArrowLimits.isLimitDiagram_iff_trivialKanFibrations_restrict c).1 hlim
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hr
  obtain ⟨s, hs⟩ := exists_section_of_rlp_monomorphisms hr
  have hA := Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
    (sJoinInl (Δ[0] : SSet.{u}) K) (leftAnodyneExtensions_simplicialJoinInl_point K) (p := c) rfl
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hA
  refine ⟨⟨s, hs, categoricalEquivalences.comp_mem _ _ ?_
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalence_of_rlp_monomorphisms hA)
      (SliceAdjunction.categoricalEquivalences_toArrowSlice _))⟩⟩
  apply categoricalEquivalences.of_postcomp s _ (categoricalEquivalence_of_rlp_monomorphisms hr)
  rw [hs]
  exact categoricalEquivalences.id_mem _

/-- The endpoints of the limiting cylinder over its original diagram. -/
theorem LimitingCylinder.endpoint_diagram {K C : SSet.{u}} {b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C}
    (l : LimitingCylinder b) (i : Fin 2) :
    sJoinInr (Δ[0] : SSet.{u}) K ≫ intervalFace (sJoin (Δ[0] : SSet.{u}) K) i ≫ l.cylinder = intervalFace K i ≫ b := by
  rw [← face_whiskerRight_assoc]
  exact congrArg (intervalFace K i ≫ ·) l.diagram

/-- The apex of each limiting cone is the corresponding endpoint of the apex edge. -/
theorem LimitingCylinder.endpoint_apex {K C : SSet.{u}} {b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C}
    (l : LimitingCylinder b) (i : Fin 2) :
    SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ l.apexEdge =
      sJoinInl (Δ[0] : SSet.{u}) K ≫ intervalFace (sJoin (Δ[0] : SSet.{u}) K) i ≫ l.cylinder := by
  rw [LimitingCylinder.apexEdge, ← Category.assoc, ← Category.assoc, comp_lift, intervalFace,
    comp_lift]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [lift_fst, Category.comp_id]
    rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), Category.id_comp]
  · simp


/-- Pullback on diagram slices, computed by the family of limiting squares at
the apex edge of a limiting extension of the given natural transformation. -/
structure PullbackAlong {K C : SSet.{u}} {p q : K ⟶ C} (b : SSet.Homotopy p q) where
  limits : LimitingCylinder b.h
  sourceComparison : LimitSliceComparison
    (intervalFace (sJoin (Δ[0] : SSet.{u}) K) 0 ≫ limits.cylinder)
    ((limits.endpoint_diagram 0).trans b.h₀)
  targetComparison : LimitSliceComparison
    (intervalFace (sJoin (Δ[0] : SSet.{u}) K) 1 ≫ limits.cylinder)
    ((limits.endpoint_diagram 1).trans b.h₁)
  arrowPullback : SliceAdjunction.ArrowSlice
      (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ limits.apexEdge) ⟶
    SliceAdjunction.ArrowSlice
      (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ limits.apexEdge)
  squares : SliceAdjunction.PullbackAlong limits.apexEdge arrowPullback
  functor : simplicialOvercategory q ⟶ simplicialOvercategory p
  comparison : AreHomotopic (functor ≫ sourceComparison.functor)
    (targetComparison.functor ≫
      eqToHom (congrArg SliceAdjunction.ArrowSlice (limits.endpoint_apex 1).symm) ≫
      arrowPullback ≫ eqToHom (congrArg SliceAdjunction.ArrowSlice (limits.endpoint_apex 0)))

/-- A specified limiting cylinder and cospan limits supply the coherent
pullback family on the original diagram slices. -/
theorem LimitingCylinder.exists_pullbackAlong {K C : SSet.{u}} [C.Quasicategory] {p q : K ⟶ C}
    {b : SSet.Homotopy p q} (l : LimitingCylinder b.h)
    (hPB : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit p c) :
    ∃ B : PullbackAlong b, B.limits = l := by
  obtain ⟨c₀⟩ := exists_limitSliceComparison _ ((l.endpoint_diagram 0).trans b.h₀) (l.isLimit 0)
  obtain ⟨c₁⟩ := exists_limitSliceComparison _ ((l.endpoint_diagram 1).trans b.h₁) (l.isLimit 1)
  obtain ⟨r, ⟨hr⟩⟩ := SliceAdjunction.exists_pullbackAlong hPB l.apexEdge
  let c := sJoinInl (Δ[0] : SSet.{u}) K ≫ intervalFace (sJoin (Δ[0] : SSet.{u}) K) 0 ≫ l.cylinder
  let : InnerFibration (pullback.snd (arrowEndpoint C 1) c) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (arrowEndpoint C 1) c)
      (isCartesianFibration_arrowTarget_iff_cospanLimits.2 hPB)).innerFibration
  let : (SliceAdjunction.ArrowSlice c).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ c)
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  have he : categoricalEquivalences c₀.functor := c₀.equivalence
  obtain ⟨v, _, hv⟩ := (categoricalEquivalences_iff_exists_inverse c₀.functor).1 he
  let a := c₁.functor ≫
    eqToHom (congrArg SliceAdjunction.ArrowSlice (l.endpoint_apex 1).symm) ≫
    r ≫ eqToHom (congrArg SliceAdjunction.ArrowSlice (l.endpoint_apex 0))
  refine ⟨⟨l, c₀, c₁, r, hr, a ≫ v, ?_⟩, rfl⟩
  have h := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hv).comp_left a
  simpa only [Category.assoc, Category.comp_id] using h


/-- The source's two limit hypotheses supply the coherent pullback family on
the original diagram slices. -/
theorem exists_pullbackAlong {K C : SSet.{u}} [C.Quasicategory] {p q : K ⟶ C}
    (hPB : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit p c)
    (hLim : HasDiagramLimits K C) (b : SSet.Homotopy p q) : Nonempty (PullbackAlong b) := by
  obtain ⟨l⟩ := exists_limitingCylinder hLim b.h
  obtain ⟨B, _⟩ := l.exists_pullbackAlong hPB
  exact ⟨B⟩

/-- The fat-join comparison commutes with restricting the given diagram
homotopy at either endpoint. -/
theorem postcomposition_restrict_comparison {K C : SSet.{u}}
    (b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C) (i : Fin 2) :
    simplicialOvercategoryRestrict (intervalFace K i) (p := b) rfl ≫ fatOvercategoryComparison _ =
      fatOvercategoryComparison b ≫ CocartesianParametrizedOvercategories.productRestriction b i := by
  let T := simplicialOvercategory b
  apply (fatOvercategoryHomEquiv _ T).injective
  apply Subtype.ext
  rw [fatOvercategoryHomEquiv_comparison,
    CocartesianParametrizedOvercategories.productRestriction_cone]
  have hc := fatOvercategoryHomEquiv_comparison b (𝟙 T)
  rw [Category.id_comp] at hc
  have hr := simplicialOvercategoryHomEquiv_restrict (intervalFace K i)
    (p := b) rfl (𝟙 T)
  rw [Category.id_comp] at hr
  rw [hr, hc, fatJoinComparison_naturality_assoc]

/-- The map induced on join slices agrees with the transport of the original
diagram homotopy from HTT Lemma 5.2.5.3(3), under the thin-to-fat comparison. -/
theorem Postcomposition.compare_fatTransport {K C : SSet.{u}} [C.Quasicategory]
    {p q : K ⟶ C} {b : SSet.Homotopy p q} (t : Postcomposition b) :
    ∃ (k : fatOvercategory p ⟶ fatOvercategory b.h),
      k ≫ CocartesianParametrizedOvercategories.productRestriction b.h 0 ≫
        eqToHom (congrArg fatOvercategory b.h₀) = 𝟙 _ ∧
      AreHomotopic (t.functor ≫ fatOvercategoryComparison q)
        (fatOvercategoryComparison p ≫ k ≫
          CocartesianParametrizedOvercategories.productRestriction b.h 1 ≫
          eqToHom (congrArg fatOvercategory b.h₁)) := by
  let B := b.h
  let hb := CocartesianParametrizedOvercategories.productRestriction_zero_rlp B
  obtain ⟨k, hk⟩ := exists_section_of_rlp_monomorphisms hb
  let s := eqToHom (congrArg fatOvercategory b.h₀.symm) ≫ k
  refine ⟨s, ?_, ?_⟩
  · change (eqToHom (congrArg fatOvercategory b.h₀.symm) ≫ k) ≫
        CocartesianParametrizedOvercategories.productRestriction B 0 ≫
        eqToHom (congrArg fatOvercategory b.h₀) = _
    rw [Category.assoc, reassoc_of% hk, eqToHom_trans, eqToHom_refl]
  have hres (i : Fin 2) {x : K ⟶ C} (hx : intervalFace K i ≫ B = x) :
      simplicialOvercategoryRestrict (intervalFace K i) hx ≫ fatOvercategoryComparison x =
        fatOvercategoryComparison B ≫ CocartesianParametrizedOvercategories.productRestriction B i ≫
          eqToHom (congrArg fatOvercategory hx) := by
    subst x
    rw [eqToHom_refl, Category.comp_id]
    exact postcomposition_restrict_comparison B i
  let r := CocartesianParametrizedOvercategories.productRestriction B 0
  have h₀ : (t.sectionMap ≫ fatOvercategoryComparison B) ≫ r =
      fatOvercategoryComparison p ≫ eqToHom (congrArg fatOvercategory b.h₀.symm) := by
    rw [← cancel_mono (eqToHom (congrArg fatOvercategory b.h₀))]
    change (t.sectionMap ≫ fatOvercategoryComparison B) ≫
        CocartesianParametrizedOvercategories.productRestriction B 0 ≫
        eqToHom (congrArg fatOvercategory b.h₀) = _
    rw [Category.assoc, ← hres 0 b.h₀, ← Category.assoc, t.section_source, Category.id_comp,
      Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have h₁ : (fatOvercategoryComparison p ≫ s) ≫ r =
      fatOvercategoryComparison p ≫ eqToHom (congrArg fatOvercategory b.h₀.symm) := by
    change fatOvercategoryComparison p ≫ (eqToHom (congrArg fatOvercategory b.h₀.symm) ≫ k) ≫ _ = _
    rw [Category.assoc, hk]
    exact congrArg (fatOvercategoryComparison p ≫ ·) (Category.comp_id _)
  obtain ⟨H, hH₀, hH₁, _⟩ := SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms hb h₀ h₁
  let d := CocartesianParametrizedOvercategories.productRestriction B 1 ≫
    eqToHom (congrArg fatOvercategory b.h₁)
  have hc : t.functor ≫ fatOvercategoryComparison q = (t.sectionMap ≫ fatOvercategoryComparison B) ≫ d := by
    rw [Postcomposition.functor, Category.assoc, hres 1 b.h₁]
    simp only [d, Category.assoc]
  let : (SSet.coherentIso.{u}).KanComplex := coherentIso_kanComplex
  let : (fatOvercategory q).Quasicategory := quasicategory_fatOvercategory q
  rw [hc, areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁]
  exact ⟨H ≫ d, by rw [← Category.assoc, hH₀],
    by rw [← Category.assoc, hH₁]; simp only [d, Category.assoc]; rfl⟩


/-- The square comparing the original transformation with its mate begins
with a triangle in the strict correspondence of the original right adjoint.
The first edge comes from the specified unit and the second from the given
transformation in the target fiber. -/
structure MixedDiagram {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    (h : SSet.Homotopy (p₀ ≫ f) p₁) where
  left : (CartesianIntervalCorrespondence.correspondence g).Cylinder
    (CartesianIntervalCorrespondence.correspondence g).sourceInclusion
    (f ≫ (CartesianIntervalCorrespondence.correspondence g).targetInclusion)
  left_unit : left.hom ≫ CartesianIntervalCorrespondence.sourceCoordinate g = η.h
  left_cocartesian : ∀ x, IsCocartesianEdge (CartesianIntervalCorrespondence.correspondence g).projection
    (IntervalCorrespondence.intervalEdge x ≫ left.hom)
  triangle : K ⊗ (Δ[2] : SSet.{u}) ⟶ (CartesianIntervalCorrespondence.correspondence g).total
  triangle_over : triangle ≫ (CartesianIntervalCorrespondence.correspondence g).projection =
    snd K Δ[2] ≫ stdSimplex.σ (1 : Fin 2)
  first : (K ◁ stdSimplex.δ (2 : Fin 3)) ≫ triangle = (p₀ ▷ (Δ[1] : SSet.{u})) ≫ left.hom
  last : (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ triangle =
    h.h ≫ (CartesianIntervalCorrespondence.correspondence g).targetInclusion

/-- Projection of the actual triangle gives the mate of the same transformation. -/
def MixedDiagram.mate {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    {η : AdjunctionUnitTransformation f g} {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    {h : SSet.Homotopy (p₀ ≫ f) p₁} (d : MixedDiagram η h) : Mate η h where
  triangle := d.triangle ≫ CartesianIntervalCorrespondence.sourceCoordinate g
  unit := by rw [← Category.assoc, d.first, Category.assoc, d.left_unit]
  original := by
    rw [← Category.assoc, d.last, Category.assoc,
      CartesianIntervalCorrespondence.targetInclusion_sourceCoordinate]

/-- The mixed diagram over the interval is the long side of the actual triangle. -/
def MixedDiagram.hom {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    {η : AdjunctionUnitTransformation f g} {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    {h : SSet.Homotopy (p₀ ≫ f) p₁} (d : MixedDiagram η h) :
    K ⊗ (Δ[1] : SSet.{u}) ⟶ (CartesianIntervalCorrespondence.correspondence g).total :=
  (K ◁ stdSimplex.δ (1 : Fin 3)) ≫ d.triangle

/-- The long side is over the whole interval. -/
theorem MixedDiagram.over {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    {η : AdjunctionUnitTransformation f g} {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    {h : SSet.Homotopy (p₀ ≫ f) p₁} (d : MixedDiagram η h) :
    d.hom ≫ (CartesianIntervalCorrespondence.correspondence g).projection =
      snd K (Δ[1] : SSet.{u}) := by
  have hδ : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) :=
    CosimplicialObject.δ_comp_σ_self' SSet.stdSimplex rfl
  rw [MixedDiagram.hom, Category.assoc, d.triangle_over, whiskerLeft_snd_assoc, hδ,
    Category.comp_id]

/-- The mixed cylinder has the supplied source, in the literal source fiber. -/
theorem MixedDiagram.source {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    {η : AdjunctionUnitTransformation f g} {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    {h : SSet.Homotopy (p₀ ≫ f) p₁} (d : MixedDiagram η h) :
    intervalFace K 0 ≫ d.hom = p₀ ≫ (CartesianIntervalCorrespondence.correspondence g).sourceInclusion := by
  rw [MixedDiagram.hom, ← Category.assoc, initial_longFace, Category.assoc, d.first,
    ← Category.assoc, face_whiskerRight, Category.assoc, d.left.atSource]

/-- The mixed cylinder has the supplied target, in the literal target fiber. -/
theorem MixedDiagram.target {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    {η : AdjunctionUnitTransformation f g} {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    {h : SSet.Homotopy (p₀ ≫ f) p₁} (d : MixedDiagram η h) :
    intervalFace K 1 ≫ d.hom = p₁ ≫ (CartesianIntervalCorrespondence.correspondence g).targetInclusion := by
  rw [MixedDiagram.hom, ← Category.assoc, final_longFace, Category.assoc, d.last, ← Category.assoc]
  exact congrArg (· ≫ (CartesianIntervalCorrespondence.correspondence g).targetInclusion) h.h₁

/-- The same mixed cylinder projects to the mate of the original transformation. -/
theorem MixedDiagram.sourceCoordinate {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    {η : AdjunctionUnitTransformation f g} {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    {h : SSet.Homotopy (p₀ ≫ f) p₁} (d : MixedDiagram η h) :
    d.hom ≫ CartesianIntervalCorrespondence.sourceCoordinate g = d.mate.hom :=
  Category.assoc _ _ _

/-- The displayed mixed diagram exists in the very correspondence used for
HTT Proposition 5.2.5.1. -/
theorem exists_mixedDiagram {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit)
    {p₀ : K ⟶ C} {p₁ : K ⟶ D} (h : SSet.Homotopy (p₀ ≫ f) p₁) :
    Nonempty (MixedDiagram η h) := by
  let M := CartesianIntervalCorrespondence.correspondence g
  let σ := stdSimplex.σ (1 : Fin 2)
  let : InnerFibration M.projection :=
    (CartesianIntervalCorrespondence.isCartesianFibration_correspondence g).innerFibration
  obtain ⟨F, hF, hFC⟩ := SliceAdjunction.exists_strictLeftCylinder η hη
  let L := (p₀ ▷ (Δ[1] : SSet.{u})) ≫ F.hom
  let R := h.h ≫ M.targetInclusion
  have hLR : intervalFace K 1 ≫ L = intervalFace K 0 ≫ R := by
    dsimp only [L, R]
    rw [← Category.assoc, face_whiskerRight, Category.assoc, F.atTarget, ← Category.assoc]
    change p₀ ≫ f ≫ M.targetInclusion = (SSet.ι₀ ≫ h.h) ≫ M.targetInclusion
    rw [h.h₀, Category.assoc]
  have hL : L ≫ M.projection = snd K Δ[1] ≫ stdSimplex.δ (2 : Fin 3) ≫ σ := by
    have hδ : stdSimplex.δ (2 : Fin 3) ≫ σ = 𝟙 (Δ[1] : SSet.{u}) :=
      CosimplicialObject.δ_comp_σ_succ' SSet.stdSimplex rfl
    dsimp only [L]
    rw [Category.assoc, F.over, whiskerRight_snd, hδ, Category.comp_id]
  have hR : R ≫ M.projection = snd K Δ[1] ≫ stdSimplex.δ (0 : Fin 3) ≫ σ := by
    have hδ : stdSimplex.δ (0 : Fin 3) ≫ σ =
        SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
      rw [show stdSimplex.δ (0 : Fin 3) ≫ σ = stdSimplex.σ (0 : Fin 1) ≫
          stdSimplex.δ (0 : Fin 2) from
        CosimplicialObject.δ_comp_σ_of_le SSet.stdSimplex (i := 0) (j := 1) (by decide),
        stdSimplex.δ_zero_eq_const, SSet.comp_const]
    have hp : M.targetInclusion ≫ M.projection =
        SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
      change (M.target ≫ pullback.fst _ _) ≫ M.projection = _
      rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
    dsimp only [R]
    rw [Category.assoc, hp, hδ, SSet.comp_const, SSet.comp_const]
  obtain ⟨T, hT, hT₂, hT₀⟩ := IntervalCorrespondence.exists_triangleCylinder M.projection σ L R hLR hL hR
  exact ⟨⟨F, hF, hFC, T, hT, hT₂, hT₀⟩⟩

/-- The original mixed relative overcategory is coCartesian, with edges
detected by its actual free vertex. -/
theorem MixedDiagram.isCocartesianFibration {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} {η : AdjunctionUnitTransformation f g} {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    {h : SSet.Homotopy (p₀ ≫ f) p₁} (d : MixedDiagram η h) :
    IsCocartesianFibration
      (AssociatedRelativeOvercategory.projection (CartesianIntervalCorrespondence.correspondence g).projection
        d.hom) := by
  let M := CartesianIntervalCorrespondence.correspondence g
  let : InnerFibration M.projection :=
    (CartesianIntervalCorrespondence.isCartesianFibration_correspondence g).innerFibration
  have hM := M.isCocartesianFibration_of_associatedLeft ⟨d.left, d.left_cocartesian⟩
  exact (CocartesianParametrizedOvercategories.isCocartesianFibration_projection hM d.hom d.over).1


/-- The literal fibers of the mixed relative overcategory, presented by the
original thin join slices. -/
@[expose]
def MixedDiagram.joinCorrespondence {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} {η : AdjunctionUnitTransformation f g} {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    {h : SSet.Homotopy (p₀ ≫ f) p₁} (d : MixedDiagram η h) :
    IntervalCorrespondence (simplicialOvercategory p₀) (simplicialOvercategory p₁) := by
  let M := CartesianIntervalCorrespondence.correspondence g
  let N := CocartesianParametrizedOvercategories.intervalCorrespondence d.hom d.over
  let E := AssociatedRelativeOvercategory.endpointDiagram d.hom d.over
  have hs : p₀ ≫ M.source = E 0 := by
    apply pullback.hom_ext
    · rw [Category.assoc, AssociatedRelativeOvercategory.endpointDiagram_fst]
      exact d.source.symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have ht : p₁ ≫ M.target = E 1 := by
    apply pullback.hom_ext
    · rw [Category.assoc, AssociatedRelativeOvercategory.endpointDiagram_fst]
      exact d.target.symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let S (i : Fin 2) := correspondenceFiber M.projection i
  let : InnerFibration M.projection :=
    (CartesianIntervalCorrespondence.isCartesianFibration_correspondence g).innerFibration
  let inst (i : Fin 2) : (S i).Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  let L := simplicialOvercategoryPostcomp p₀ M.source ≫
    eqToHom (congrArg simplicialOvercategory hs) ≫ fatOvercategoryComparison (E 0)
  let R := simplicialOvercategoryPostcomp p₁ M.target ≫
    eqToHom (congrArg simplicialOvercategory ht) ≫ fatOvercategoryComparison (E 1)
  have hL : categoricalEquivalences L := by
    let : (S 0).Quasicategory := inst 0
    exact categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_simplicialOvercategoryPostcomp p₀ M.source M.sourceEquivalence)
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
        (categoricalEquivalences_fatOvercategoryComparison _))
  have hR : categoricalEquivalences R := by
    let : (S 1).Quasicategory := inst 1
    exact categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_simplicialOvercategoryPostcomp p₁ M.target M.targetEquivalence)
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
        (categoricalEquivalences_fatOvercategoryComparison _))
  exact
    { total := N.total
      projection := N.projection
      source := L ≫ N.source
      target := R ≫ N.target
      sourceEquivalence := categoricalEquivalences.comp_mem _ _ hL N.sourceEquivalence
      targetEquivalence := categoricalEquivalences.comp_mem _ _ hR N.targetEquivalence }

section MixedFaces

variable {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
  {η : AdjunctionUnitTransformation f g} {p₀ : K ⟶ C} {p₁ : K ⟶ D}
  {h : SSet.Homotopy (p₀ ≫ f) p₁} (d : MixedDiagram η h)

/-- The ambient projection used for the mixed diagram. -/
abbrev mixedProjection (g : D ⟶ C) :=
  (CartesianIntervalCorrespondence.correspondence g).projection

/-- The original base triangle has two final vertices at the target. -/
abbrev mixedBaseTriangle : (Δ[2] : SSet.{u}) ⟶ Δ[1] :=
  stdSimplex.σ (1 : Fin 2)

/-- The restriction of the original base triangle to a face. -/
abbrev mixedBaseFace (i : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[1] :=
  stdSimplex.δ i ≫ mixedBaseTriangle

/-- The original mixed triangle as a diagram over its full triangular base. -/
def MixedDiagram.triangleParameter :
    K ⊗ (Δ[2] : SSet.{u}) ⟶ pullback (mixedProjection g) mixedBaseTriangle :=
  pullback.lift d.triangle (snd K Δ[2]) d.triangle_over

@[reassoc (attr := simp)]
theorem MixedDiagram.triangleParameter_fst :
    d.triangleParameter ≫ pullback.fst (mixedProjection g) mixedBaseTriangle = d.triangle :=
  pullback.lift_fst ..

@[reassoc (attr := simp)]
theorem MixedDiagram.triangleParameter_snd :
    d.triangleParameter ≫ pullback.snd (mixedProjection g) mixedBaseTriangle = snd K Δ[2] :=
  pullback.lift_snd ..

/-- The original restricted diagram on the literal ambient pullback for face `i`. -/
def MixedDiagram.faceParameter (i : Fin 3) :
    K ⊗ (Δ[1] : SSet.{u}) ⟶ pullback (mixedProjection g) (mixedBaseFace i) :=
  pullback.lift ((K ◁ stdSimplex.δ i) ≫ d.triangle) (snd K Δ[1]) (by
    rw [Category.assoc, d.triangle_over, whiskerLeft_snd_assoc])

@[reassoc (attr := simp)]
theorem MixedDiagram.faceParameter_fst (i : Fin 3) :
    d.faceParameter i ≫ pullback.fst (mixedProjection g) (mixedBaseFace i) =
      (K ◁ stdSimplex.δ i) ≫ d.triangle :=
  pullback.lift_fst ..

@[reassoc (attr := simp)]
theorem MixedDiagram.faceParameter_snd (i : Fin 3) :
    d.faceParameter i ≫ pullback.snd (mixedProjection g) (mixedBaseFace i) = snd K Δ[1] :=
  pullback.lift_snd ..

/-- The short face at the source retains exactly the supplied unit cylinder. -/
theorem MixedDiagram.faceParameter_first :
    d.faceParameter 2 ≫ pullback.fst (mixedProjection g) (mixedBaseFace 2) =
      (p₀ ▷ (Δ[1] : SSet.{u})) ≫ d.left.hom :=
  (d.faceParameter_fst _).trans d.first

/-- The long face retains exactly the mixed homotopy. -/
theorem MixedDiagram.faceParameter_long :
    d.faceParameter 1 ≫ pullback.fst (mixedProjection g) (mixedBaseFace 1) = d.hom :=
  d.faceParameter_fst _

/-- The short face at the target retains the originally supplied transformation. -/
theorem MixedDiagram.faceParameter_last :
    d.faceParameter 0 ≫ pullback.fst (mixedProjection g) (mixedBaseFace 0) =
      h.h ≫ (CartesianIntervalCorrespondence.correspondence g).targetInclusion :=
  (d.faceParameter_fst _).trans d.last

/-- The actual ambient map from a mixed face to the mixed triangle. -/
def mixedFaceInclusion (g : D ⟶ C) (i : Fin 3) :
    pullback (mixedProjection g) (mixedBaseFace i) ⟶
      pullback (mixedProjection g) mixedBaseTriangle :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ stdSimplex.δ i) (by
    rw [Category.assoc]
    exact pullback.condition)

private theorem mixedFaceInclusion_over (g : D ⟶ C) (i : Fin 3) :
    mixedFaceInclusion g i ≫ pullback.snd _ mixedBaseTriangle =
      pullback.snd _ (mixedBaseFace i) ≫ stdSimplex.δ i :=
  pullback.lift_snd ..

private theorem isPullback_mixedFaceInclusion (g : D ⟶ C) (i : Fin 3) :
    IsPullback (mixedFaceInclusion g i) (pullback.snd _ (mixedBaseFace i))
      (pullback.snd _ mixedBaseTriangle) (stdSimplex.δ i) := by
  apply IsPullback.of_right _ (mixedFaceInclusion_over g i)
    (IsPullback.of_hasPullback (mixedProjection g) mixedBaseTriangle)
  change IsPullback (mixedFaceInclusion g i ≫ pullback.fst _ _)
    (pullback.snd _ _) (mixedProjection g) (mixedBaseFace i)
  rw [show mixedFaceInclusion g i ≫ pullback.fst _ _ = pullback.fst _ (mixedBaseFace i)
    from pullback.lift_fst ..]
  exact IsPullback.of_hasPullback _ _

private theorem faceParameter_restrict (i : Fin 3) :
    d.faceParameter i ≫ mixedFaceInclusion g i =
      (K ◁ stdSimplex.δ i) ≫ d.triangleParameter := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, d.triangleParameter_fst,
      show mixedFaceInclusion g i ≫ pullback.fst _ _ = pullback.fst _ (mixedBaseFace i)
      from pullback.lift_fst .., d.faceParameter_fst]
  · rw [Category.assoc, Category.assoc, d.triangleParameter_snd, mixedFaceInclusion_over,
      d.faceParameter_snd_assoc, whiskerLeft_snd]

open ParametrizedFatOvercategory in
/-- The actual parametrized fat overcategory of a face maps to the actual
fat overcategory over the triangle, without altering its parameter. -/
def MixedDiagram.faceSliceMap (i : Fin 3) :
    obj (pullback.snd _ (mixedBaseFace i)) (d.faceParameter i) ⟶
      obj (pullback.snd _ mixedBaseTriangle) d.triangleParameter :=
  changeBaseMap (mixedFaceInclusion_over g i) (faceParameter_restrict d i)

open ParametrizedFatOvercategory in
/-- The face comparison preserves the original free-vertex map into the ambient pullback. -/
@[reassoc (attr := simp)]
theorem MixedDiagram.faceSliceMap_projection (i : Fin 3) :
    d.faceSliceMap i ≫ projection (pullback.snd _ mixedBaseTriangle) d.triangleParameter =
      projection (pullback.snd _ (mixedBaseFace i)) (d.faceParameter i) ≫ mixedFaceInclusion g i :=
  changeBaseMap_projection _ _

open ParametrizedFatOvercategory in
/-- Restricting the mixed triangle's actual fat slice to any actual face gives a
pullback, using the original parameter on that face. -/
theorem MixedDiagram.isPullback_faceSliceMap (i : Fin 3) :
    IsPullback (d.faceSliceMap i)
      (projection (pullback.snd _ (mixedBaseFace i)) (d.faceParameter i) ≫ pullback.snd _ _)
      (projection (pullback.snd _ mixedBaseTriangle) d.triangleParameter ≫ pullback.snd _ _)
      (stdSimplex.δ i) :=
  isPullback_changeBaseMap_over (isPullback_mixedFaceInclusion g i)
    (faceParameter_restrict d i) (d.faceParameter_snd i)


open ParametrizedFatOvercategory in
/-- The total fat overcategory of the actual mixed triangle is coCartesian
over that original triangle of base changes. -/
theorem MixedDiagram.isCocartesianFibration_triangleSlice
    [C.Quasicategory] [D.Quasicategory] :
    IsCocartesianFibration
      (projection (pullback.snd _ mixedBaseTriangle) d.triangleParameter ≫
        pullback.snd (mixedProjection g) mixedBaseTriangle) := by
  let M := CartesianIntervalCorrespondence.correspondence g
  let : InnerFibration M.projection :=
    (CartesianIntervalCorrespondence.isCartesianFibration_correspondence g).innerFibration
  have hM := M.isCocartesianFibration_of_associatedLeft ⟨d.left, d.left_cocartesian⟩
  have hP := isCocartesianFibration_of_isPullback
    (IsPullback.of_hasPullback (mixedProjection g) mixedBaseTriangle) hM
  exact (CocartesianParametrizedOvercategories.isCocartesianFibration_projection hP
    d.triangleParameter d.triangleParameter_snd).1

open ParametrizedFatOvercategory in
/-- A coCartesian edge in the actual slice of a face is detected by the
same edge in the fat overcategory of the original mixed triangle. -/
theorem MixedDiagram.isCocartesianEdge_faceSliceMap_iff
    [C.Quasicategory] [D.Quasicategory] (i : Fin 3)
    (e : (Δ[1] : SSet.{u}) ⟶ obj (pullback.snd _ (mixedBaseFace i)) (d.faceParameter i)) :
    IsCocartesianEdge
      (projection (pullback.snd _ (mixedBaseFace i)) (d.faceParameter i) ≫
        pullback.snd (mixedProjection g) (mixedBaseFace i)) e ↔
    IsCocartesianEdge
      (projection (pullback.snd _ mixedBaseTriangle) d.triangleParameter ≫
        pullback.snd (mixedProjection g) mixedBaseTriangle) (e ≫ d.faceSliceMap i) :=
  CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback
    d.isCocartesianFibration_triangleSlice (d.isPullback_faceSliceMap i) e

end MixedFaces

end
end HigherToposTheory.DiagramSliceAdjunction
