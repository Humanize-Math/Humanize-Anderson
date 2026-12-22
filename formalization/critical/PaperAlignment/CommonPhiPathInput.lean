import PaperAlignment.CommonPhiDynamic
import Critical.TransitEndSamples

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiPathInputFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open Method Method.Vary Method.MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Gauge Gauge.Shot Gauge.Room

variable {t δ : ℝ} {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}
variable {Gₐ : KineticMatrix} {hₐ : matrixCube Gₐ (1/8)}
local notation "decisionMatrix" => matrixHeat Gₐ hₐ

namespace Position
variable (h : Position s w) (hj : j < s.grid.k) (z : Space Ω)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
open scoped ContinuousMap
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open RollingNoise.Six
open scoped ENNReal
variable {n : ℕ}

private theorem moment_sample (hn : n ≠ 0) (ψ : UnitTorusMollifier) :
    MemLp (ψ.sample (Seed.copy W 0) h.data.i.ε) n ν₀ := by
  have hm := ψ.measurable_sample (Seed.copy W 0) h.data.i.ε
  refine (integrable_norm_rpow_iff hm.aestronglyMeasurable (by exact_mod_cast hn)
    (by simp)).mp ?_
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  refine (ψ.integrable_one_add_sample_norm_pow (Seed.copy W 0) h.data.i.positive n).mono'
    ((hm.norm.pow_const n).aestronglyMeasurable) (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _

theorem restored_scale_moment (hw : -w.1 < A+2) (hn : n ≠ 0) :
    MemLp (Gaussian.noiseJet s.surface h.indexScale) n ν₀ := by
  have ha : Real.exp (-(A+2)) < h.data.i.ε := by
    rw [data,record_scale,Real.exp_lt_exp]
    exact neg_lt_neg hw
  obtain ⟨d⟩ := jet_split φ
  have e := d.sample_eq (Real.exp_pos _) s.surface_coupled h.indexScale ha
  exact (memLp_congr_ae e).mpr (((h.moment_sample hn d.up).const_smul d.a).sub
    ((h.moment_sample hn d.down).const_smul d.b))

theorem restored_jet_moment (hw : -w.1 < A+2) (hn : n ≠ 0) (v : Input) :
    MemLp (h.initialJet v s.surface ∘ restore W) n ν₀ := by
  have hf : MemLp (h.field ∘ restore W) n ν₀ := by
    have he : h.field ∘ restore W = φ.sample (Seed.copy W 0) h.data.i.ε :=
      funext fun _ => restore_field W φ _ _
    rw [he]
    exact h.moment_sample hn φ
  have hs : MemLp (fun z => (v.1 * Real.exp w.1) •
      s.surface z (h.indexScale,h.indexScale)) n ν₀ := by
    have he : (fun z => (v.1 * Real.exp w.1) • s.surface z (h.indexScale,h.indexScale)) =
        fun z => (-v.1) • Gaussian.noiseJet s.surface h.indexScale z := by
      funext z
      rw [Gaussian.noiseJet,smul_smul,neg_mul_neg]
      have ht : (h.indexScale:ℝ) = Real.exp w.1 := by
        change h.data.i.ε = _
        rw [data,record_scale,neg_neg]
      rw [ht]
    rw [he]
    exact (h.restored_scale_moment hw hn).const_smul (-v.1)
  have hr : MemLp (h.rawJet v s.surface ∘ restore W) n ν₀ :=
    ((retain.lipschitz.comp_memLp (map_zero _) hf).const_smul v.2.1.2.1).add
      ((retain.lipschitz.comp_memLp (map_zero _) hs).const_smul w.2.1.2.1)
  exact multiplication.lipschitz.comp_memLp (map_zero _)
    ((memLp_const (v.2.1.1 • (1:Field))).sub hr)

end Position
end Critical.Shield.Prescribed
