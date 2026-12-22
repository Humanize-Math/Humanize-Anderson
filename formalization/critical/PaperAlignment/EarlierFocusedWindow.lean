import PaperAlignment.EarlierFocusedPulse
import PaperAlignment.EarlierFocusedColumns

/-! Simultaneous heat preimages over every actual decision level. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedWindowUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
set_option Elab.async false

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
namespace Room
open Shot Board

def EarlierFocusGrid (m : Method q.setup) {A u : ℝ} (s : Mesh q.setup A u) (α C : ℝ) :=
  ∀ j < s.k,
    let t := s.t (j+1)
    let r := Real.sqrt t
    t ≤ 1 ∧ 2*Real.pi*r ≤ 1 ∧
      ∀ {S : ℝ} (hS : 0 < S), S ≤ t → S ≤ α*t →
      ∀ i y, LocalLeg (warm_pos hS) ((m.probes r).p i y) y r 1 C

theorem earlier_focus_grid (m : Method q.setup) (family : Alarm.Family m) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
      ∀ᶠ A in atTop, ∀ {u : ℝ} (s : Mesh q.setup A u), EarlierFocusGrid m s α C := by
  obtain ⟨α,C,hα,hC,h⟩ := earlier_focused_preimages family
  refine ⟨α,C,hα,hC,?_⟩
  have hπ : ∀ᶠ r : ℝ in 𝓝[>] 0, 2*Real.pi*r ≤ 1 := by
    have hh : Tendsto (fun r : ℝ => 2*Real.pi*r) (𝓝[>] 0) (𝓝 (2*Real.pi*0)) :=
      (continuous_const.mul continuous_id').continuousWithinAt
    exact (hh.eventually (gt_mem_nhds (by simp : 2*Real.pi*(0:ℝ) < 1))).mono
      fun _ hx => le_of_lt hx
  filter_upwards [Method.meshes (hπ.and h) q.setup] with A hh u s j hj t r
  obtain ⟨hπ,hp⟩ := hh s j hj
  have ht := s.pos (j+1)
  refine ⟨s.unit _ hj, hπ,?_⟩
  intro S hS _ hα'
  refine hp (warm_pos hS) ?_
  rw [Real.sq_sqrt ht.le]
  linarith only [hS,hα']

end Room
end Gauge
end Critical.Shield.Method.Vary