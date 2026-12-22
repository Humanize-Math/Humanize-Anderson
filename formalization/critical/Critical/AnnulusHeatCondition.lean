import Critical.AnnulusHeatFirst

/-! T:Z on the complete raw Gaussian channels, read in the physical potential. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularHeatConditionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000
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

namespace Board
variable (b : Board s w N θ C) {k : ℕ}
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r" => Tangent.Radii.radius N A θ
local notation "h₀" => b.room.self_of_nhds
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "TangentV" => Tangent.Match.Velocity MatrixData
variable {i l : ℕ}

local instance annularHeatCondSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularHeatCondBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

abbrev Marker (N A θ : ℝ) (k : ℕ) := Tag (lattice N A θ k) (annulus N θ)

def sampleRow (hk : k ≤ endIndex) (X : TangentV) (e : Marker N A θ k)
    (t : UnitTorus) :=
  b.good.indicator (fun z =>
    Shot.trim A (b.reading (e.1.1.isLt.trans_le hk) X (place e t) z /
      Shot.factor A (r₀) w.2.1.2.1 X))

theorem conditional (hk : k ≤ endIndex) (X : TangentV)
    (e : Marker N A θ k) (t : UnitTorus)
    {g : Raw.Tape ((h₀).channels (last)) → ℝ} (hg : Measurable g)
    {D : ℝ} (hd : ∀ u, |g u| ≤ D) :
    let d := b.motion hk X
    let V := Raw.localField W ((h₀).channels (last)) ((d.pairs.stencil (last)).region e t)
    let Y := d.perturb.localY t e
    let F := b.sampleRow hk X e t
    (∫ z, g (V z) * Y z ∂ν₀) = (∫ z, g (V z) * F z ∂ν₀) -
      (∫ z, g (V z) ∂ν₀) * (∫ z, F z ∂ν₀) := by
  intro d V Y F
  let G := scan (b.walk X k) N θ k
  have he : G.G e t =ᵐ[ν₀] F :=
    (b.row_formula hk X e.1.1.isLt).mono fun _ hz => hz (place e t)
  refine (G.conditional_row W ((h₀).channels (last))
    (d.pairs.stencil (last)) e t hg hd).trans ?_
  exact congrArg₂ (· - ·)
    (integral_congr_ae (he.mono fun z hz => congrArg (g (V z) * ·) hz))
    (congrArg (fun c => (∫ z, g (V z) ∂ν₀) * c) (integral_congr_ae he))

theorem retained (hk : k ≤ endIndex) (X : TangentV)
    (e : Marker N A θ k) (t : UnitTorus)
    (hb : ∀ z ∈ b.good, |b.reading (e.1.1.isLt.trans_le hk) X (place e t) z| ≤
      Real.exp (10*A) * Shot.factor A (r₀) w.2.1.2.1 X) (z : ℕ → Ω) :
    b.sampleRow hk X e t z * Shot.factor A (r₀) w.2.1.2.1 X =
      b.good.indicator (b.reading (e.1.1.isLt.trans_le hk) X (place e t)) z := by
  by_cases hz : z ∈ b.good
  · have hc := Shot.factor_pos A (r₀) w.2.1.2.1 X
    rw [sampleRow,Set.indicator_of_mem hz,Set.indicator_of_mem hz,Shot.trim_eq,
      div_mul_cancel₀ _ hc.ne']
    rw [abs_div,abs_of_pos hc,div_le_iff₀ hc]
    exact hb z hz
  rw [sampleRow,Set.indicator_of_not_mem hz,Set.indicator_of_not_mem hz,zero_mul]

end Board
end Gauge
end Critical.Shield.Method.Vary
