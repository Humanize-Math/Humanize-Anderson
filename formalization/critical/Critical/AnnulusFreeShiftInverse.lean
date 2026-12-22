import Critical.AnnulusFreeJointMove
import Critical.AnnulusPointObserved

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularShiftInverseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 830000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)

variable {h} {x : UnitTorus} {z z' : ℕ → Ω}

theorem MovedTape.inverse (ha : h.MovedTape x z z') (hm : MovingProbes m)
    (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (f : UnitTorusL2) :
    (h.contact hj hy).G z' (torusTranslationIsometry x f) =
      torusTranslationIsometry x ((h.contact hj hy).G z f) := by
  let a := h.contact hj hy
  have ht (u) : a.T z' (relocate x u) = torusTranslationIsometry x (a.T z u) := by
    rw [Contact.T,Contact.T,RealAxis.HeatSymbol.screened_apply,RealAxis.HeatSymbol.screened_apply]
    change ((h.stage j).A (restore W z')) (relocate x u) +
      a.a.L a.s (relocate x u) = torusTranslationIsometry x
        (((h.stage j).A (restore W z)) u + a.a.L a.s u)
    rw [ha.transports hm j u,map_add,relocate_coe]
    congr 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [RealAxis.HeatSymbol.L,torusFourierMultiplier_repr,Stay.repr_shift,Stay.repr_shift,
      torusFourierMultiplier_repr,mul_assoc]
  have hh := (a.inverse z').inverse_apply (relocate x ⟨a.G z f,(a.inverse z).inDomain f⟩)
  rw [ht,(a.inverse z).apply_inverse,relocate_coe] at hh
  exact hh

end Room

namespace Shot
variable (a : Contact (ℕ → Ω) β) (z z' : ℕ → Ω)

theorem sandwich_move (v : State) {D E : UnitTorusOperator} (x : UnitTorus)
    (hG : ∀ f, a.G z' (torusTranslationIsometry x f) = torusTranslationIsometry x (a.G z f))
    (hD : ∀ f, E (torusTranslationIsometry x f) = torusTranslationIsometry x (D f))
    (f : UnitTorusL2) :
    sandwich a z' v E (torusTranslationIsometry x f) =
      torusTranslationIsometry x (sandwich a z v D f) := by
  have hk (u) : insertion a z' v (torusTranslationIsometry x u) =
      torusTranslationIsometry x (insertion a z v u) := by
    change kineticJet v (lift a z' (torusTranslationIsometry x u)) =
      torusTranslationIsometry x (kineticJet v (lift a z u))
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [Stay.repr_shift,kineticJet_repr,kineticJet_repr,lift_eq,lift_eq,hG,
      Stay.repr_shift,mul_assoc]
  simp only [sandwich,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.add_apply,map_smul,map_add,hG,hD,hk]

end Shot
end Gauge
end Critical.Shield.Method.Vary
