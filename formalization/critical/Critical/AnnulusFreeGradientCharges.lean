import Critical.AnnulusFreeGradientDecay

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance gradientChargesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance gradientChargesSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance gradientChargesBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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

/-- Spatial fourth moments of the two solution columns and weighted L² costs
of the actual amplitudes written at earlier layers. -/
structure GradientCharges (h : s.Room w) (π : ℕ → H →L[ℝ] RealTorusL2)
    (k : ℕ) (z : ℕ → Ω) (a : Contact (ℕ → Ω) β) (ht : 0 < t)
    (κ r P : ℝ) (Q : UnitTorus → H → H) (L : ℝ) where
  C : ℝ
  F : ℕ → ℝ
  columns : h.ColumnPrices a k z ht κ r C F
  total : ∀ d : H, (a.base^2)⁻¹ * (|w.2.1.2.1| * ‖π 0 d‖ * Real.sqrt C +
    ∑ i ∈ Finset.range k, (fee) i * Spatial.Gate.energy (h.incidence π i z d) *
      Real.sqrt (F i)) ≤ P * ‖d‖
  far : ∀ c e : UnitTorus, L < dist c e → ∀ d : H,
    (a.base^2)⁻¹ * h.weighted_fee π k z (Q c d) (-(4*κ)) r c C F ≤
      P * ‖d‖ * Real.exp (2*κ*(dist c e/r))

theorem gradient_charges (hk : k ≤ s.grid.k) :
    ∀ᵐ z ∂ν₀, z ∈ h.safe k →
      ∀ (a : Contact (ℕ → Ω) β) {t : ℝ} (ht : 0 < t)
      {κ r P L : ℝ} {Q : UnitTorus → H → H},
      0 ≤ κ → 0 < r → 0 ≤ P → 2*r ≤ L → h.GradientCharges π k z a ht κ r P Q L →
      let f := fun d p => physicalHeatSmoothedKernel ht (sandwiched a z (h.jointRate π k z d)) p
      (∀ d : H, ∀ p : PT, ‖f d p‖ ≤ P * ‖d‖ * Real.exp (-(2*κ)*(dist p.1 p.2/r))) ∧
        ∀ c e : UnitTorus, L < dist c e → ∀ d : H, ∀ p : PT, dist p.1 e ≤ r/2 →
          ‖f (Q c d) p‖ ≤ P * ‖d‖ * Real.exp (-κ*(dist c e/r)) *
            Real.exp (-κ*(dist p.1 p.2/r)) := by
  filter_upwards [h.gradient_kernel π hk] with z hz
  intro hs a t ht κ r P L Q hκ hr hp hl hq f
  constructor
  · intro d p
    refine (hz hs d a ht hκ hr hq.columns p).trans ?_
    exact h.fee_direct_decay π d hq.C hq.F hκ hr (by positivity) (by positivity)
      p.1 p.2 (hq.total d)
  intro c e he d p he'
  have hb : 2 ≤ dist c e/r := (le_div_iff₀ hr).mpr (hl.trans he.le)
  refine (hz hs (Q c d) a ht hκ hr hq.columns p).trans ?_
  exact h.fee_remote_decay π (Q c d) hq.C hq.F hκ hr (by positivity) (by positivity)
    hb he' (hq.far c e he d)

end Room
end Gauge
end Critical.Shield.Method.Vary
