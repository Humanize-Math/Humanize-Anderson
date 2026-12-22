import Critical.AnnulusEvenStart

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusEvenSignalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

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
open scoped ContinuousMap


open VaryMatrix
namespace Room
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "Op" => UnitTorusOperator
local notation "n₀" => (⌊A⌋₊:ℝ)





open Tangent
open Outer.Residual
open scoped ENNReal
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open RollingNoise.Six

theorem signal_128 (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
      (∀ᶠ u in 𝓝 w, s.Room u) → A/2 ≤ -w.1 →
      Even.Bound ν₀ 128 (fun z => ‖h.noise z‖ + ‖Gaussian.noiseJet s.surface h.indexScale z‖)
        (Real.exp (7*A)) := by
  obtain ⟨d⟩ := jet_split φ
  filter_upwards [sample_128 φ W,sample_128 d.up W,sample_128 d.down W,
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (1+‖d.a‖+‖d.b‖))]
      with A ha hu hd hs
  intro s w h hw hL
  have he : h.data.i.length = -w.1 := record_length h.pos w.2.1
  have hl := hL.trans_eq he.symm
  have hh := he.le.trans h.hi
  have h₁ := (ha _ hl hh).norm
  have h₂ := ((hu _ hl hh).scale d.a).sub ((hd _ hl hh).scale d.b) (by decide)
  have he' := d.sample_eq (Real.exp_pos _) s.surface_coupled h.indexScale (h.interior_scale hw)
  have h₃ : Even.Bound ν₀ 128 (Gaussian.noiseJet s.surface h.indexScale)
      (‖d.a‖*Real.exp (6*A)+‖d.b‖*Real.exp (6*A)) := by
    refine h₂.major (h.noiseJet_mem hw (by decide : (128:ℕ) ≠ 0)).1 ?_
    exact he'.mono fun _ hz => (congrArg norm hz).le
  refine (h₁.add h₃.norm (by decide)).mono ?_
  refine le_trans (le_of_eq (show _ = (1+‖d.a‖+‖d.b‖)*Real.exp (6*A) by ring)) ?_
  refine (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le).trans_eq ?_
  rw [←Real.exp_add]
  ring_nf

end Room
end Gauge
end Critical.Shield.Method.Vary
