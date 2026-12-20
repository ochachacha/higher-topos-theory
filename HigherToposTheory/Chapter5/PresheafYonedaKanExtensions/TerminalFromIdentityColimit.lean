module

public import HigherToposTheory.Chapter4.InfinityColimitComparison
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter4.InitialObjectDuality
import LeanFormalizations.Quasicategories.LeftAnodyneOvercategoryRestriction
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open scoped Simplicial CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

namespace IdentityColimit

noncomputable section

variable {K E : SSet.{u}}

private abbrev P := (Δ[0] : SSet.{u})
private abbrev Cone (J : SSet.{u}) := simplicialJoin J P

private def attach (q : Cone E ⟶ E) (b : Cone K ⟶ E) :
    simplicialJoin K (Δ[1] : SSet.{u}) ⟶ E :=
  simplicialJoinBifunctor.map (𝟙 K ×ₘ (simplicialJoinStdIso 0 0).inv) ≫
    (simplicialJoinAssociator K P P).inv ≫
    simplicialJoinBifunctor.map (b ×ₘ 𝟙 P) ≫ q

set_option backward.isDefEq.respectTransparency false in
private theorem attach_first (q : Cone E ⟶ E)
    (hq : simplicialJoinInl E P ≫ q = 𝟙 E) (b : Cone K ⟶ E) :
    simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ attach q b = b := by
  have h : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInl P P := by rw [← simplicialJoinStdIso_zero_zero_inl, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [attach, ← Functor.map_comp_assoc, prod_comp, Category.id_comp, h,
    ← simplicialJoinInl_comp_associator, Category.assoc, Iso.hom_inv_id_assoc,
    reassoc_of% (simplicialJoinInl_naturality b (𝟙 P)), hq, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem attach_last (q : Cone E ⟶ E) (b : Cone K ⟶ E) :
    simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ attach q b =
      simplicialJoinBifunctor.map ((simplicialJoinInl K P ≫ b) ×ₘ 𝟙 P) ≫ q := by
  have h : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInr P P := by rw [← simplicialJoinStdIso_zero_zero_inr, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [attach, ← Functor.map_comp_assoc, prod_comp, Category.id_comp, h,
    ← simplicialJoinMapInl_comp_associator, Category.assoc, Iso.hom_inv_id_assoc,
    ← Functor.map_comp_assoc, prod_comp, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem attach_base (q : Cone E ⟶ E)
    (hq : simplicialJoinInl E P ≫ q = 𝟙 E) (b : Cone K ⟶ E) :
    simplicialJoinInl K Δ[1] ≫ attach q b = simplicialJoinInl K P ≫ b := by
  have h := (reassoc_of% (simplicialJoinInl_naturality (𝟙 K) (stdSimplex.δ (1 : Fin 2)))) (attach q b)
  rw [attach_first q hq b] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
private theorem attach_apices (q : Cone E ⟶ E) (b : Cone K ⟶ E) :
    simplicialJoinInr K Δ[1] ≫ attach q b =
      (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map ((simplicialJoinInr K P ≫ b) ×ₘ 𝟙 P) ≫ q := by
  rw [attach, reassoc_of% (simplicialJoinInr_naturality (𝟙 K) (simplicialJoinStdIso 0 0).inv), ← simplicialJoinMapInr_comp_associator,
    Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc,
    prod_comp, Category.id_comp]

private def apexEdge (q : Cone E ⟶ E) : (Δ[1] : SSet.{u}) ⟶ E :=
  (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map ((simplicialJoinInr E P ≫ q) ×ₘ 𝟙 P) ≫ q

private theorem attach_apices_eq (q : Cone E ⟶ E) (b : Cone K ⟶ E)
    (h : simplicialJoinInr K P ≫ b = simplicialJoinInr E P ≫ q) :
    simplicialJoinInr K Δ[1] ≫ attach q b = apexEdge q := by
  rw [attach_apices, h, apexEdge]

private abbrev underEdge (q : Cone E ⟶ E)
    (hq : simplicialJoinInl E P ≫ q = 𝟙 E) (b : Cone K ⟶ E) :
    (joinExtensions (simplicialJoinInl K P ≫ b)) _⦋1⦌ :=
  (joinExtensionsSimplexEquiv _ ⦋1⦌).symm ⟨attach q b, attach_base q hq b⟩

private theorem underlying_underEdge (q : Cone E ⟶ E)
    (hq : simplicialJoinInl E P ≫ q = 𝟙 E) (b : Cone K ⟶ E)
    (h : simplicialJoinInr K P ≫ b = simplicialJoinInr E P ≫ q) :
    (joinExtensionsProjection (simplicialJoinInl K P ≫ b)).app (op ⦋1⦌) (underEdge q hq b) =
      SSet.yonedaEquiv (apexEdge q) :=
  congrArg SSet.yonedaEquiv (attach_apices_eq q b h)

private theorem isIso_underEdge_of_isIso_apexEdge [E.Quasicategory] (q : Cone E ⟶ E)
    (hq : simplicialJoinInl E P ≫ q = 𝟙 E) (b : Cone K ⟶ E)
    (h : simplicialJoinInr K P ≫ b = simplicialJoinInr E P ≫ q)
    (hq' : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (apexEdge q))))) :
    IsIso (HomotopyCategory.homMk (Edge.mk' (underEdge q hq b))) := by
  let f := joinExtensionsProjection (simplicialJoinInl K P ≫ b)
  let hf : IsLeftFibration f := (isLeftFibration_iff_leftFibrations f).2
    (leftFibrations_joinExtensionsProjection (simplicialJoinInl K P ≫ b))
  let : (joinExtensions (simplicialJoinInl K P ≫ b)).Quasicategory := quasicategory_joinExtensions _
  apply isIso_homMk_of_isLeftFibration f hf
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hq'
  exact (isIso_homMk_iff_nonempty_invStruct _).2 ⟨I.ofEq (underlying_underEdge q hq b h).symm⟩

private theorem underEdge_first (q : Cone E ⟶ E)
    (hq : simplicialJoinInl E P ≫ q = 𝟙 E) (b : Cone K ⟶ E) :
    (joinExtensions (simplicialJoinInl K P ≫ b)).δ 1 (underEdge q hq b) =
      (joinExtensionsSimplexEquiv (simplicialJoinInl K P ≫ b) ⦋0⦌).symm ⟨b, rfl⟩ := by
  apply Under.UnderMorphism.ext
  exact attach_first q hq b

private theorem underEdge_last (q : Cone E ⟶ E)
    (hq : simplicialJoinInl E P ≫ q = 𝟙 E) (b : Cone K ⟶ E)
    (a : K ⟶ E) (ha : a = simplicialJoinInl K P ≫ b)
    (c : Cone K ⟶ E)
    (h : simplicialJoinBifunctor.map (a ×ₘ 𝟙 P) ≫ q = c)
    (hc : simplicialJoinInl K P ≫ c = simplicialJoinInl K P ≫ b) :
    (joinExtensions (simplicialJoinInl K P ≫ b)).δ 0 (underEdge q hq b) =
      (joinExtensionsSimplexEquiv (simplicialJoinInl K P ≫ b) ⦋0⦌).symm ⟨c, hc⟩ := by
  apply Under.UnderMorphism.ext
  exact (attach_last q b).trans ((congrArg (fun t ↦ simplicialJoinBifunctor.map (t ×ₘ 𝟙 P) ≫ q) ha.symm).trans h)

open CategoryTheory in
private theorem isIso_apexEdge_of_colimit_restriction [E.Quasicategory]
    (q : Cone E ⟶ E) (hq : simplicialJoinInl E P ≫ q = 𝟙 E)
    (a : K ⟶ E) (b : Cone K ⟶ E)
    (hb : simplicialJoinInl K P ≫ b = a)
    (h : simplicialJoinBifunctor.map (a ×ₘ 𝟙 P) ≫ q = b)
    (hcol : IsColimitDiagram b) :
    IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (apexEdge q)))) := by
  let p := simplicialJoinInl K P ≫ b
  let T := joinExtensions p
  let v : T _⦋0⦌ := (joinExtensionsSimplexEquiv p ⦋0⦌).symm ⟨b, rfl⟩
  let b' := (simplicialUndercategoryVertexEquiv p).symm ⟨b, rfl⟩
  have hcol' : IsInfinityColimit p b' := (isInfinityColimit_iff_isColimitDiagram _ _).2
    (by simp only [b', Equiv.apply_symm_apply]; exact hcol)
  have hb' : (simplicialUndercategoryIsoShared p).hom.app (op ⦋0⦌) b' = v := by
    apply Under.UnderMorphism.ext
    have hval := simplicialUndercategoryHomEquiv_stdSimplex_right p ⦋0⦌ (SSet.yonedaEquiv.symm b')
    rw [Equiv.apply_symm_apply, ← simplicialUndercategoryVertexEquiv_apply_val] at hval
    rw [simplicialUndercategoryIsoShared_hom_app_right, ← hval]
    change (simplicialUndercategoryVertexEquiv p b').val = b
    simp only [b', Equiv.apply_symm_apply]
    rfl
  have hv : IsInitial T v := hb' ▸ (isInfinityColimit_iff_isColimitCocone p b').1 hcol'
  let : T.Quasicategory := quasicategory_joinExtensions p
  obtain ⟨hv'⟩ := ((SimplicialMap.isHInitial_iff_isInitial v).2 hv).isInitial_homotopyCategory
  let e := (Edge.mk' (underEdge q hq b)).ofEq (underEdge_first q hq b)
    (underEdge_last q hq b a hb.symm b h rfl)
  have he : HomotopyCategory.homMk e = 𝟙 _ := hv'.hom_ext _ _
  let f := joinExtensionsProjection p
  have heMap : IsIso (HomotopyCategory.homMk (e.map f)) := by
    have hId := congrArg ((mapHomotopyCategory f).map) he
    rw [(mapHomotopyCategory f).map_id] at hId
    rw [← SSet.mapHomotopyCategory_map_homMk, hId]
    exact ⟨⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩⟩
  have hEnd : simplicialJoinInr K P ≫ b = simplicialJoinInr E P ≫ q := by
    rw [← h, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
  have hEdge : (e.map f).edge = SSet.yonedaEquiv (apexEdge q) :=
    underlying_underEdge q hq b hEnd
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 heMap
  exact (isIso_homMk_iff_nonempty_invStruct _).2 ⟨I.ofEq hEdge⟩


set_option backward.isDefEq.respectTransparency false in
private theorem extends_coneWithApex [E.Quasicategory] (q : Cone E ⟶ E)
    (hq : simplicialJoinInl E P ≫ q = 𝟙 E)
    (hIso : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (apexEdge q)))))
    {L : SSet.{u}} (i : K ⟶ L) [Mono i] (a : L ⟶ E) (b : Cone K ⟶ E)
    (hb : simplicialJoinInl K P ≫ b = i ≫ a)
    (ht : simplicialJoinInr K P ≫ b = simplicialJoinInr E P ≫ q) :
    ∃ c : Cone L ⟶ E, simplicialJoinInl L P ≫ c = a ∧
      simplicialJoinInr L P ≫ c = simplicialJoinInr E P ≫ q ∧
      simplicialJoinBifunctor.map (i ×ₘ 𝟙 P) ≫ c = b := by
  let p := i ≫ a
  let u := joinExtensionsRestrict i a
  let f := joinExtensionsProjection p
  let : (joinExtensions a).Quasicategory := quasicategory_joinExtensions a
  let : (joinExtensions p).Quasicategory := quasicategory_joinExtensions p
  let hU : IsLeftFibration u := (isLeftFibration_iff_leftFibrations _).2
    (leftFibrations_joinExtensionsRestrict_of_mono i a)
  let hF : IsLeftFibration f := (isLeftFibration_iff_leftFibrations _).2
    (leftFibrations_joinExtensionsProjection p)
  let v : (joinExtensions a) _⦋0⦌ :=
    Under.homMk (simplicialJoinBifunctor.map (a ×ₘ 𝟙 P) ≫ q) (by
      change simplicialJoinInl L P ≫ simplicialJoinBifunctor.map (a ×ₘ 𝟙 P) ≫ q = a
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hq, Category.comp_id])
  let v₀ : (joinExtensions p) _⦋0⦌ := Under.homMk b hb
  let r : (joinExtensions p) _⦋1⦌ := Under.homMk (attach q b) ((attach_base q hq b).trans hb)
  have h₀ : (joinExtensions p).δ 1 r = v₀ := by
    apply Under.UnderMorphism.ext
    exact attach_first q hq b
  have h₁ : (joinExtensions p).δ 0 r = u.app (op ⦋0⦌) v := by
    apply Under.UnderMorphism.ext
    change simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ attach q b =
      simplicialJoinBifunctor.map (i ×ₘ 𝟙 P) ≫ simplicialJoinBifunctor.map (a ×ₘ 𝟙 P) ≫ q
    rw [attach_last, hb, ← Functor.map_comp_assoc, prod_comp, Category.id_comp]
  let e := (Edge.mk' r).ofEq h₀ h₁
  have hE : IsIso (HomotopyCategory.homMk e) := by
    apply isIso_homMk_of_isLeftFibration f hF
    obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hIso
    have eEq : (e.map f).edge = SSet.yonedaEquiv (apexEdge q) := by
      exact congrArg SSet.yonedaEquiv (attach_apices_eq q b ht)
    exact (isIso_homMk_iff_nonempty_invStruct _).2 ⟨I.ofEq eEq.symm⟩
  obtain ⟨v', _, hv', _, _⟩ := exists_equivalence_lift_at_target_of_isLeftFibration u hU e hE
  refine ⟨v'.right, Under.w v', ?_, ?_⟩
  · have he : simplicialJoinBifunctor.map (i ×ₘ 𝟙 P) ≫ v'.right = b := congrArg Under.Hom.right hv'
    calc
      simplicialJoinInr L P ≫ v'.right =
          simplicialJoinInr K P ≫ simplicialJoinBifunctor.map (i ×ₘ 𝟙 P) ≫ v'.right := by
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
      _ = simplicialJoinInr E P ≫ q := by rw [he, ht]
  · exact congrArg Under.Hom.right hv'

open MorphismProperty in
set_option backward.isDefEq.respectTransparency false in
/-- The apex of an identity cone is final when its restriction along the
given diagram is an actual colimit cocone. -/
theorem isFinal_apex_of_identityCone_and_colimit_restriction [E.Quasicategory]
    (q : simplicialJoin E (Δ[0] : SSet.{u}) ⟶ E)
    (hq : simplicialJoinInl E (Δ[0] : SSet.{u}) ≫ q = 𝟙 E)
    (a : K ⟶ E) (b : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ E)
    (h : simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q = b)
    (hcol : HigherToposTheory.IsColimitDiagram b) :
    IsFinal E (SSet.yonedaEquiv (simplicialJoinInr E (Δ[0] : SSet.{u}) ≫ q)) := by
  have hb : simplicialJoinInl K P ≫ b = a := by
    rw [← h, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hq, Category.comp_id]
  have hIso := isIso_apexEdge_of_colimit_restriction q hq a b hb h hcol
  let t : (Δ[0] : SSet.{u}) ⟶ E := simplicialJoinInr E P ≫ q
  rw [isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection, ← SSet.yonedaEquiv_symm_zero,
    Equiv.symm_apply_apply, trivialKanFibrations_eq_rlp_monomorphisms]
  intro A B i hi
  refine ⟨?_⟩
  intro d u sq
  let s : (Δ[0] : SSet.{u}) ⟶ E := t
  let p := simplicialOvercategoryProjection s
  let b' := simplicialOvercategoryHomEquiv s A d
  have hbase : simplicialJoinInl A P ≫ b'.val = i ≫ u :=
    (simplicialOvercategoryProjection_homEquiv s d).symm.trans sq.w
  let : Mono i := hi
  obtain ⟨c, hc, hct, hci⟩ := extends_coneWithApex q hq hIso i u b'.val hbase b'.property
  let l := (simplicialOvercategoryHomEquiv s B).symm ⟨c, hct⟩
  have hL : (simplicialOvercategoryHomEquiv s B l).val = c :=
    congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryHomEquiv s B) ⟨c, hct⟩)
  refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
  · apply (simplicialOvercategoryHomEquiv s A).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, hL]
    exact hci
  · rw [simplicialOvercategoryProjection_homEquiv, hL]
    exact hc


end

end IdentityColimit

end LeanFormalizations.Quasicategories
