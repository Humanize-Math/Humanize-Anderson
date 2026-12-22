import Critical.AnnulusEvenCover
import Critical.TangentFlowSensor

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularEvenMaskFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 120000
set_option synthInstance.maxHeartbeats 120000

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


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Room
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
variable {l : ℕ}

def fluctuation (m : Method q.setup) (A : ℝ) :=
  responseGain m * m.d.squareConstant * (2*(A^4+2))^4

theorem fluctuation_nn (m : Method q.setup) (A : ℝ) : 0 ≤ fluctuation m A := by
  have hh := responseGain_nonneg m
  have ht := m.d.squareConstant_nonneg
  unfold fluctuation
  positivity

theorem local_mask_price (hk : k ≤ endIndex) (hl : l < level s N θ k)
    {c : ℝ} (hh : d.Higher X 256 H c)
    (hp : RateProbes s K) (hm : sensorCost q K ≤ Real.exp A)
    (ha : s.Account (Real.exp (2*A))) (hb : Real.exp (-A) ≤ (A^32)⁻¹)
    (hr : d.SensorPrice X k l H c) (x : UnitTorus) :
    ∃ Y : (ℕ → Ω) → ℝ, (∀ z, 0 ≤ Y z) ∧
      Even.Bound (d.pointLaw k) 128 Y (fluctuation m A*((σ₀)⁻¹*(2*((A^32)⁻¹*H)))) ∧
      ∀ z a, dist a x ≤ A^4 * Real.sqrt (s.grid.t (l+1)) →
        |(h₀).maskRate l z (v₀) (d.state hk X z l) a| ≤ Y z := by
  obtain ⟨F,hF,h₁,h₂,h₃,h₄⟩ := d.sensor_fill hk hl hh hp hm ha hb hr
  let V (z) := d.state hk X z l
  let c₀ := (σ₀)
  have hc : 0 < c₀ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have ht := hl.trans_le (s.scheduled d.fit d.small hk).bound
  have hx := (h₃ x).pos
  have hn := mul_nonneg (inv_nonneg.mpr hc.le) hx
  have he (y) := (h₃ y).scale c₀⁻¹
  simp only [Real.norm_of_nonneg (inv_nonneg.mpr hc.le),smul_eq_mul] at he
  have hu : ∀ᵐ z ∂d.pointLaw k, ∀ a, dist a x ≤ A^4 * Real.sqrt (s.grid.t (l+1)) →
      (h₀).mask l z a ≠ 0 → ∀ y, dist y a ≤ Real.sqrt (s.grid.t (l+1)) →
      ‖(h₀).vectorRate l z (v₀) (V z) y‖ ≤ c₀⁻¹*F z y := by
    filter_upwards [h₄] with z hz
    intro a _ h y hy
    exact (le_inv_mul_iff₀ hc).mpr (hz _ _ h hy)
  obtain ⟨Y,hY,hme,hmom,hy⟩ := (h₀).mask_local_moment ht (v₀) V
    (E:=(h₀).safe (level s N θ k)) (by decide : 0 < 128) hn (by positivity : 0 ≤ A^4)
    (fun z y => c₀⁻¹*F z y) (measurable_const.mul hF)
    (fun z y => mul_nonneg (inv_nonneg.mpr hc.le) (h₁ z y))
    (fun z => by
      obtain ⟨b,hb⟩ := h₂ z
      exact ⟨c₀⁻¹*b,fun y => mul_le_mul_of_nonneg_left (hb y) (inv_nonneg.mpr hc.le)⟩)
    (fun y => (he y).upper) x hu
  exact ⟨Y,hY,⟨mul_nonneg (fluctuation_nn _ _) hn,hme,hmom⟩,hy⟩

end Board
end Gauge
end Critical.Shield.Method.Vary

