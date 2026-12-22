import Critical.AnnulusObserve
import Critical.AnnulusEntry
import Critical.TransitArcPinOwn

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcPinMotionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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


namespace Shot

variable {g : Gauge W φ m B A} {U : (ℕ → Ω) → Operator}


namespace MotionData
variable (d : MotionData g U)

namespace Annuli
variable {d} {a : d.Annuli} {v : (ℕ → Ω) → Operator}


theorem Evolves.cancel {F : (ℕ → Ω) → ℝ} {D : (ℕ → Ω) → Operator →L[ℝ] ℝ}
    (e : a.Evolves v M) (c : Sensor v F D) (hD : ∀ z, ‖D z‖ ≤ K) :
    Integrable (fun z => D z (U z)) ν₀ ∧ (∫ z, D z (U z) ∂ν₀) = 0 := by
  rw [d.eq]
  refine d.b.admissible (a.charts.usable (c.functional e.measured e.derivative hD e.crude) ?_)
  filter_upwards [e.paths] with t ht
  intro p hp
  obtain ⟨⟨l⟩,hr⟩ := ht p hp
  exact ⟨l.shift c,Region.rotate_of_flow c e.measured hD hr⟩

theorem Evolves.linear (e : a.Evolves v M) (h : ∀ z, ‖v z‖ ≤ K)
    (ℓ : Operator →L[ℝ] ℝ) :
    Integrable (fun z => ℓ (U z)) ν₀ ∧ (∫ z, ℓ (U z) ∂ν₀) = 0 := by
  refine e.cancel (F:=fun z => ℓ (v z)) (D:=fun _ => ℓ) ?_ (fun _ => le_rfl)
  exact ⟨ℓ,fun _ => rfl,fun _ => ℓ.contDiff.contDiffAt,fun _ => ℓ.hasFDerivAt,
    ⟨‖ℓ‖*K,fun z => (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h z)
      (norm_nonneg _))⟩,_,ℓ.lipschitz.lipschitzOnWith⟩

end Annuli
end MotionData
end Shot
end Gauge
end Critical.Shield.Method.Vary
