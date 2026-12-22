import Critical.TransitFlatMaskSquare
import Critical.JointSparse
import Critical.MeterJetMeas

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance edgeMaskDiffFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot
namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

local instance edgeChangeMeas : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance edgeChangeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

theorem mask_difference_integrable {w' : Input} (h : s.Room w) (h' : s.Room w') (j : ℕ) :
    Integrable (fun z => maskEnergy (h'.mask j z) (h.mask j z)) ν₀ := by
  have hm (z : ℕ → Ω) (x : UnitTorus) : |h'.mask j z x - h.mask j z x| ≤ 1 := by
    have hu (b : Input) (r : s.Room b) : r.mask j z x ∈ Icc (0:ℝ) 1 := by
      rw [r.mask_eq]
      exact ψ_range _
    obtain ⟨hl,hr⟩ := hu _ h
    obtain ⟨hl',hr'⟩ := hu _ h'
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hun (E : Set (ℕ → Ω)) : (ν₀).real E ≤ 1 := by
    simpa using measureReal_mono (μ:=ν₀) (subset_univ E)
  exact (sparse_energy (μ:=ν₀) (h'.mask_meas j).measurable (h.mask_meas j).measurable
    (L:=1) (ε:=0) (fun _ => hun _) (fun _ => hun _) (fun x => by
      simp only [not_lt.mpr (hm _ x),setOf_false,measureReal_empty,le_refl]) hm).1

end Room
end Gauge
end Critical.Shield.Method.Vary
