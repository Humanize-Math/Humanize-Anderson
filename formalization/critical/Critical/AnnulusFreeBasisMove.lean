import Critical.AnnulusFreeVelocityMove
import Critical.AnnulusFreeStartMove

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance responseMoveBasisFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent.FreeSum
local notation "Op" => UnitTorusOperator
variable {x : UnitTorus} {z z' : ℕ → Ω}

variable (h : s.Room w)

theorem frozen_transport (π : Coupling W (shiftNoise x)) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hm : MovingProbes m) (hj : j ≤ s.grid.k)
    (ht : ∀ z z', h.MovedTape x z z' → ∀ i < j,
      Transports x (h.frozenLayer i z) (h.frozenLayer i z'))
    (he : ∀ z v, h.frozenJet v s.surface j z = h.jet v s.surface j z) :
    ∀ᵐ z ∂π.law, ∀ v, ∀ f : UnitTorusL2,
      h.tangentJet j z.2 v (torusTranslationIsometry x f) =
        torusTranslationIsometry x (h.tangentJet j z.1 v f) := by
  let b := Module.finBasis ℝ Input
  filter_upwards [h.moved_data π,
    ae_all_iff.mpr (fun i => h.initial_move π hw (b i))] with z hz hi
  intro v f
  let T := torusTranslationIsometry x
  let L : Input →ₗ[ℝ] UnitTorusL2 :=
    (((ContinuousLinearMap.apply ℂ UnitTorusL2 (T f)).restrictScalars ℝ).toLinearMap).comp
      (h.tangentJet j z.2)
  let R : Input →ₗ[ℝ] UnitTorusL2 := T.toLinearEquiv.toLinearMap.restrictScalars ℝ |>.comp
    ((((ContinuousLinearMap.apply ℂ UnitTorusL2 f).restrictScalars ℝ).toLinearMap).comp
      (h.tangentJet j z.1))
  have hl : L = R := by
    apply b.ext
    intro i
    change h.tangentJet j z.2 (b i) (T f) = T (h.tangentJet j z.1 (b i) f)
    simp only [tangentJet,onBasis,b,Basis.constr_basis,← he]
    exact hz.velocity_move hm (ht _ _ hz) hj _ (hi i) f
  exact LinearMap.congr_fun hl v

end Room
end Gauge
end Critical.Shield.Method.Vary
