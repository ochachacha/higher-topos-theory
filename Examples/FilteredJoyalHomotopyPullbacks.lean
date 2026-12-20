module

import HigherToposTheory.Chapter5.FilteredJoyalHomotopyPullbacks
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter4.LeftFibrationColimitCones
import HigherToposTheory.Chapter5.FilteredContractible
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence

/-!
Use the two distinct coordinate maps from the product of coherent intervals
to the coherent interval. Their strict pullback is Joyal homotopy Cartesian.
The two original projections distinguish the diagonal vertices over the
different endpoints of the interval.
-/

open CategoryTheory Limits MorphismProperty Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsInitial isInitial_iff_boundary)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.Examples.FilteredJoyalHomotopyPullbacks

noncomputable section

private abbrev E := coherentIso.{0}
private abbrev X : SSet.{0} := E ⨯ E
private abbrev p : X ⟶ E := prod.fst
private abbrev q : X ⟶ E := prod.snd
private abbrev P := pullback p q
private abbrev a : P ⟶ X := pullback.fst p q
private abbrev b : P ⟶ X := pullback.snd p q
private abbrev κ := Cardinal.aleph0.{0}
private abbrev τ := Cardinal.aleph.{1} 1

private theorem rlpE : (monomorphisms SSet.{0}).rlp (terminal.from E) :=
  coherentIso.rlp_terminal_from

private theorem rlpP : (monomorphisms SSet.{0}).rlp p :=
  (monomorphisms SSet.{0}).rlp.of_isPullback (IsPullback.of_hasBinaryProduct' E E).flip rlpE

private theorem rlpQ : (monomorphisms SSet.{0}).rlp q :=
  (monomorphisms SSet.{0}).rlp.of_isPullback (IsPullback.of_hasBinaryProduct' E E) rlpE

private theorem rlpX : (monomorphisms SSet.{0}).rlp (terminal.from X) := by
  rw [← terminal.comp_from p]
  exact (monomorphisms SSet.{0}).rlp.comp_mem _ _ rlpP rlpE

private theorem leftFibration_of_rlp {C D : SSet.{0}} {f : C ⟶ D}
    (hf : (monomorphisms SSet.{0}).rlp f) : IsLeftFibration f := by
  intro n i _
  exact hf (horn (n + 1) i).ι (by infer_instance)

private theorem quasicategory_of_terminal_rlp (C : SSet.{0})
    (hC : (monomorphisms SSet.{0}).rlp (terminal.from C)) : C.Quasicategory := by
  let : (⊤_ SSet.{0}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  let : InnerFibration (terminal.from C) :=
    ⟨LeanFormalizations.Quasicategories.leftFibrations_le_innerFibrations _
      ((isLeftFibration_iff_leftFibrations _).1 (leftFibration_of_rlp hC))⟩
  exact quasicategory_of_innerFibration (terminal.from C)

private theorem filtered_of_terminal_rlp (C : SSet.{0})
    (hC : (monomorphisms SSet.{0}).rlp (terminal.from C)) : IsKappaFiltered C τ := by
  refine ⟨quasicategory_of_terminal_rlp C hC, Cardinal.isRegular_aleph_one, ?_⟩
  intro K _ d
  let i := simplicialRightConeDiagram.app K
  let s : CommSq d i (terminal.from C) (terminal.from (simplicialRightCone K)) :=
    ⟨terminal.hom_ext _ _⟩
  let : HasLiftingProperty i (terminal.from C) := hC i (LeanFormalizations.Quasicategories.mono_rightConeInclusion K)
  exact ⟨s.lift, s.fac_left⟩

private theorem colimitDiagram_terminal {K : SSet.{0}}
    (c : simplicialRightCone K ⟶ ⊤_ SSet.{0}) : IsColimitDiagram c := by
  let d := simplicialRightConeDiagram.app K ≫ c
  change IsInitial (simplicialUndercategory d) _
  refine isInitial_iff_boundary.2 fun n f _ ↦ ⟨(simplicialUndercategoryHomEquiv d _).symm
    ⟨terminal.from _, terminal.hom_ext _ _⟩, ?_⟩
  exact (simplicialUndercategoryHomEquiv d _).injective (Subtype.ext (terminal.hom_ext _ _))

private theorem colimits_of_terminal_rlp (C : SSet.{0})
    (hC : (monomorphisms SSet.{0}).rlp (terminal.from C)) : HasKappaFilteredColimitsBelow C κ τ := by
  intro K _ hK d
  let c := terminal.from (simplicialRightCone K)
  obtain ⟨c', hd, _, hc⟩ := exists_colimitDiagram_lift_of_isLeftFibration
    (terminal.from C) (leftFibration_of_rlp hC) hK.isWeaklyContractible d c
    (terminal.hom_ext _ _) (colimitDiagram_terminal c)
  exact ⟨c', hd, hc⟩

private theorem preserves_of_rlp {C D : SSet.{0}} {f : C ⟶ D}
    (hf : (monomorphisms SSet.{0}).rlp f) : PreservesKappaFilteredColimitsBelow f κ τ := by
  intro K _ hK c hc
  exact (isColimitDiagram_iff_comp_of_isLeftFibration f
    (leftFibration_of_rlp hf) hK.isWeaklyContractible c).1 hc

private theorem cofinal_of_rlp {C D : SSet.{0}} {f : C ⟶ D}
    (hf : (monomorphisms SSet.{0}).rlp f) : IsKappaCofinal f κ := by
  intro K _ _ d
  apply isWeaklyCofinal_of_trivialKanFibrations
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  intro A B i hi
  let : Mono i := hi
  exact hasLiftingProperty_simplicialUndercategoryPostcomp i d f
    (hf _ (simplicialJoin_map_mono (𝟙 K) i))

/-- Both conclusions on cofinality are about the original projections, and
both projections take different values on the specified two vertices. -/
example : IsKappaFiltered P τ ∧ IsKappaCofinal a κ ∧ IsKappaCofinal b κ ∧
    ∃ x y : P _⦋0⦌, a.app (op ⦋0⦌) x ≠ a.app (op ⦋0⦌) y ∧
      b.app (op ⦋0⦌) x ≠ b.app (op ⦋0⦌) y := by
  let : X.Quasicategory := quasicategory_of_terminal_rlp X rlpX
  let : E.Quasicategory := quasicategory_of_terminal_rlp E rlpE
  have hp : categoricalFibrations p := fun _ _ i hi ↦ rlpP i hi.1
  let pb := IsPullback.of_hasPullback p q
  let : P.Quasicategory := (SSet.quasicategory_and_isofibration_of_isPullback
    pb (categoricalFibrations_le_quasicategoryIsofibrations _ hp)).1
  obtain ⟨hP, ha, hb⟩ := (IsJoyalHomotopyCartesian.of_isPullback pb hp).filtered_and_kappaCofinal
    Cardinal.isRegular_aleph0 Cardinal.isRegular_aleph_one (by simp)
    (filtered_of_terminal_rlp X rlpX) (filtered_of_terminal_rlp X rlpX) (filtered_of_terminal_rlp E rlpE)
    (colimits_of_terminal_rlp X rlpX) (colimits_of_terminal_rlp X rlpX) (colimits_of_terminal_rlp E rlpE)
    (preserves_of_rlp rlpP) (preserves_of_rlp rlpQ) (cofinal_of_rlp rlpP) (cofinal_of_rlp rlpQ)
  let d : E ⟶ X := prod.lift (𝟙 E) (𝟙 E)
  let s : E ⟶ P := pullback.lift d d (by simp [p, q, d])
  let x := s.app (op ⦋0⦌) coherentIso.x₀
  let y := s.app (op ⦋0⦌) coherentIso.x₁
  have hap : s ≫ a ≫ p = 𝟙 E := by simp [s, d, p]
  have hbq : s ≫ b ≫ q = 𝟙 E := by simp [s, d, q]
  refine ⟨hP, ha, hb, x, y, ?_, ?_⟩
  · intro h
    have he := congrArg (p.app (op ⦋0⦌)) h
    change (s ≫ a ≫ p).app (op ⦋0⦌) coherentIso.x₀ =
      (s ≫ a ≫ p).app (op ⦋0⦌) coherentIso.x₁ at he
    rw [hap] at he
    exact coherentIso_x₀_ne_x₁ he
  · intro h
    have he := congrArg (q.app (op ⦋0⦌)) h
    change (s ≫ b ≫ q).app (op ⦋0⦌) coherentIso.x₀ =
      (s ≫ b ≫ q).app (op ⦋0⦌) coherentIso.x₁ at he
    rw [hbq] at he
    exact coherentIso_x₀_ne_x₁ he

end

end HigherToposTheory.Examples.FilteredJoyalHomotopyPullbacks
