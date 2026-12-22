import PaperAlignment.PowerMicroKernel
import PaperAlignment.PowerMicroPolynomial
import PaperAlignment.PowerMicroPotential

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro


open Board Board.Green Tangent.Even Tangent.Even.Pieces
variable [HeatRatio] [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem earliest (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (D : ℕ) (hJ : 0 ≤ J) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      (h : s.Room (-A,x,0)) {R T : ℝ},
      Trajectory.Body.Safe β J A x → Inward (s.sample x) P R T →
      Through (s.sample x) P (-β*A) R →
      ∀ {j : ℕ} {t : ℝ} (hj : j < s.grid.k) (ht : t ∈ s.grid.arc j),
      Real.exp t^2 ≤ thermalSpan*s.startTime →
      ∀ p : UnitTorus × UnitTorus,
      (ν₀).real {z | A^(-1/8:ℝ)/2 < entrySizeRatio (h.contact hj.le ht) p (Real.exp t) z}
        ≤ Real.exp (-greenRate D A*A)/8 := by
  have hn : initialOrder D ≠ 0 := by unfold initialOrder;omega
  obtain ⟨C,hC,hc⟩ := potential_finite W φ m B thermalSpan hJ hn
  filter_upwards [hc,initial_tail (μ:=ν₀) D (firstScale q thermalSpan C)]
    with A ha hu s x h R T hx hi ht j t hj hy hτ p
  exact hu (first_kernel h hj hy thermalSpan_pos hτ hC (ha h hx hi ht hj hy hτ) p)
end Critical.Shield.Method.Vary.Gauge.Room
end
