import Critical.AnnulusFreeGradientPricing
import Critical.MeterSensorJets
import Critical.MeterSandwich

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance gradientColumnFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance gradientColumnSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance gradientColumnBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}

variable (π : ℕ → H →L[ℝ] RealTorusL2)

open Spatial.Fourth
local notation "V" => UnitTorusL2
local notation "fee" => fun i => q.setup.M / (s.grid.t (i+1))

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ} {a : Contact (ℕ → Ω) β} {t : ℝ} {ht : 0 < t} {κ r C : ℝ} {F : ℕ → ℝ}

def column (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (ht : 0 < t) (x : UnitTorus) :=
  a.G z (physicalHeatVector ht x)

structure ColumnPrices (h : s.Room w) (a : Contact (ℕ → Ω) β) (k : ℕ)
    (z : ℕ → Ω) (ht : 0 < t) (κ r C : ℝ) (F : ℕ → ℝ) : Prop where
  plain : ∀ x, Cost (weightedColumn (4*κ) r x (column a z ht x)) C
  early : ∀ i < k, ∀ x,
    ActiveCost (h.activeZone i z) (gradientHeat s i (column a z ht x)) x (4*κ) r (F i)

def sandwiched (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (T : Op) :=
  (((a.base^2)⁻¹:ℝ):ℂ) • (a.G z * (T * a.G z))

theorem sandwiched_norm (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (ht : 0 < t)
    (T : Op) (p : PT) :
    ‖physicalHeatSmoothedKernel ht (sandwiched a z T) p‖ =
      (a.base^2)⁻¹ * ‖⟪T (column a z ht p.2),column a z ht p.1⟫_ℂ‖ := by
  rw [physicalHeatSmoothedKernel,sandwiched,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,inner_smul_right,
    ← Shot.green_symm,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    ← inner_conj_symm,Complex.norm_conj]
  rfl

theorem gradient_kernel (hk : k ≤ s.grid.k) :
    ∀ᵐ z ∂ν₀, z ∈ h.safe k → ∀ d : H, ∀ (a : Contact (ℕ → Ω) β) {t : ℝ} (ht : 0 < t)
      {κ r C : ℝ} {F : ℕ → ℝ}, 0 ≤ κ → 0 < r → h.ColumnPrices a k z ht κ r C F →
      ∀ p : PT,
      ‖physicalHeatSmoothedKernel ht (sandwiched a z (h.jointRate π k z d)) p‖ ≤
        (a.base^2)⁻¹ * h.weighted_fee π k z d (4*κ) r p.2 C F *
          Real.exp (-(8*κ)*(dist p.1 p.2/r)) := by
  filter_upwards [h.weighted_noise π hk] with z hz
  intro he d a t ht κ r C F hκ hr hcol p
  rw [← h.frozenSafe_eq hk] at he
  rw [sandwiched_norm,← h.frozenNoise_eq π k z,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hw := hz (h.frozenSafe_good he) d (by positivity : 0 ≤ 4*κ) hr
    (hcol.plain p.2) (hcol.plain p.1) (fun i hi => hcol.early i hi p.2)
    (fun i hi => hcol.early i hi p.1)
  rw [show 2*(4*κ) = 8*κ by ring,dist_comm p.2 p.1] at hw
  exact hw

end Room
end Gauge
end Critical.Shield.Method.Vary
