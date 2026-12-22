import Critical.SpatialFourthReady
import Critical.SpatialFourthFibres
import Critical.TransitLockedContact

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthTapeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R : ℝ} {f : UnitTorusDomain}


open Spatial.Gate
variable {i : ℕ} {u : UnitTorusL2} {C T D₀ M : ℝ} {z : ℕ → Ω}
local notation "μ" => (volume : Measure UnitTorus)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₀" => Real.sqrt (σ₀)
local notation "r₁" => Real.sqrt τ
local notation "range₀" => m.C*(⌊A⌋₊:ℝ)*(r₁)

set_option Elab.async false
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem sample_frame (j : ℕ) (u : Space Ω) :
    (m.startAt h.data.i s.grid B h.data.c h.data.kinetic (decisionMatrix) s.rolling_good.2.1.1 j j).A
      (m.data W φ h.data.i s.grid j u) = (h.frozenStage j).A u :=
  m.same_start W φ h.data.i s.grid B h.data.c h.data.kinetic (decisionMatrix)
    s.rolling_good.2.1.1 j j le_rfl u

theorem layer_fibres [StandardBorelSpace Ω] [Nonempty Ω]
    (j : ℕ) {E : Set (Space Ω)} (hE : MeasurableSet E) :
    ∃ B, MeasurableSet B ∧ (ν₀).real B ≤ (supply P).real E ∧
      ∀ z ∉ B, ∃ u ∉ E, (h.frozenStage j).A u = h.frozenLayer j z := by
  have ht := m.data_measurable W φ h.data.i s.grid j
  have he := m.restore_law W φ h.data.i s.grid j
  obtain ⟨B,hB,hp,hb⟩ := Tangent.Cylindrical.record_fibres ht
    (ht.comp (restore_measurable W)) he hE
  refine ⟨B,hB,hp,?_⟩
  intro z hz
  obtain ⟨u,hu,he⟩ := hb z hz
  refine ⟨u,hu,?_⟩
  rw [frozenLayer,← h.sample_frame,← h.sample_frame,he]
  rfl

end Room
end Gauge
end Critical.Shield.Method.Vary
