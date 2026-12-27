module

public import HigherToposTheory.Chapter7.WielandOriginalOrbitCoverCone
import all HigherToposTheory.Chapter7.WielandOuterNativeProbeComparison

/-! # The outer right Kan comparison for an original Wieland cover

The original sheaf cone supplies the limit on total probes. Its comparison
with the outer counit uses the actual factorization and comma indices.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet
open HigherToposTheory.SieveFactorization
open scoped Simplicial

namespace HigherToposTheory.WielandProfiniteSite

noncomputable section

variable {p : ℕ} [Fact p.Prime] {x : WielandObj p} (S : Sieve x)

set_option quotPrecheck false
local notation "U₁" => SSet.uliftFunctor.{1,0}
local notation "I" => orbitInclusion p
local notation "D" => spaces.{0}
local notation "Rₛ" => S.functorPushforward I

set_option backward.isDefEq.respectTransparency false in
/-- The sheaf's original covering cone gives the limit on the literal total
factorization diagram, with the original value at the covered orbit. -/
theorem orbitSheafCoverTotalCone_limit
    (F : (wielandInfinitySheaves p : SSet) _⦋0⦌) (hS : S ∈ wielandTopology p x) :
    let d := orbitCoverTotalCone S (orbitSheafCoverCone S F)
    simplicialLeftConeDiagram.app _ ≫ d = orbitFactorizationDiagram Rₛ (nativeOrbitDiagram F.val) ∧
      simplicialLeftConePoint.app _ ≫ d =
        SSet.const ((nativeOrbitDiagram F.val).app (op ⦋0⦌) (ULift.up (opObjEquiv.symm (nerveVertex x)))) ∧
      IsLimitDiagram d := by
  dsimp only
  obtain ⟨hb, hl⟩ := orbitCoverTotalCone_limit S (nativeOrbitDiagram F.val) (orbitSheafCoverCone S F)
    (orbitSheafCoverCone_base S F) (orbitSheafCoverCone_isLimit S F hS)
  refine ⟨hb, ?_, hl⟩
  let c := orbitSheafCoverCone S F
  let j := (U₁).map (opFunctor.map (CategoryTheory.nerveMap (orbitCoverTotalProjection S)))
  let k := (U₁).map (nerveOpIso S.arrows.category).inv
  change simplicialLeftConePoint.app _ ≫
    simplicialLeftConeFunctor.map j ≫ simplicialLeftConeFunctor.map k ≫ c = _
  rw [← Functor.map_comp_assoc, ← Category.assoc, ← simplicialLeftConePoint.naturality, Functor.const_obj_map]
  exact (congrArg (· ≫ c) (Category.id_comp _)).trans (orbitSheafCoverCone_point S F)

end

end HigherToposTheory.WielandProfiniteSite
