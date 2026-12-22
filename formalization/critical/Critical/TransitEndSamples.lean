import Critical.OriginVelocityThin
import Critical.OriginJetDisplacement

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitEndSamplesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge.Room
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

open RollingNoise.Six
open scoped ENNReal

theorem interior_scale (hw : ∀ᶠ u in 𝓝 w, s.Room u) :
    Real.exp (-(A+2)) < h.data.i.ε := by
  have he : ∀ᶠ x in 𝓝 w.1, s.Room (x,w.2) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hw
  obtain ⟨x,hx,he⟩ := (show ∀ᶠ x in 𝓝[<] w.1, x < w.1 ∧ s.Room (x,w.2) from
    (Filter.Eventually.and self_mem_nhdsWithin (he.filter_mono nhdsWithin_le_nhds))).exists
  rw [Room.data,record_scale,Real.exp_lt_exp]
  have hi : -x ≤ A+2 := he.hi
  linarith only [hx,hi]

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

/-- At each interior cutoff, the scale derivative is a difference of two
smooth convolutions, hence has finite moments of every positive order. -/
theorem noiseJet_mem (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hn : n ≠ 0) :
    MemLp (Gaussian.noiseJet s.surface h.indexScale) n ν₀ := by
  obtain ⟨d⟩ := jet_split φ
  have e := d.sample_eq (Real.exp_pos _) s.surface_coupled h.indexScale (h.interior_scale hw)
  exact (memLp_congr_ae e).mpr (((h.moment_sample hn d.up).const_smul d.a).sub
    ((h.moment_sample hn d.down).const_smul d.b))

theorem initialJet_mem (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hn : n ≠ 0) (v : Input) :
    MemLp (h.initialJet v s.surface) n ν₀ := by
  have hv : MemLp (Shot.velocityNoise h v) n ν₀ :=
    ((h.moment_sample hn φ).const_smul v.2.1.2.1).add
      ((h.noiseJet_mem hw hn).const_smul (-v.1*w.2.1.2.1))
  have hr : MemLp (h.rawJet v s.surface) n ν₀ := by
    rw [funext (Shot.rawJet_eq h v)]
    exact retain.lipschitz.comp_memLp (map_zero _) hv
  exact multiplication.lipschitz.comp_memLp (map_zero _)
    ((memLp_const (v.2.1.1 • (1:Field))).sub hr)

/-- The finite prefix amplifies an integrable physical perturbation by
a deterministic factor. This is only a finiteness statement at fixed cutoff. -/
theorem jet_mem (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hn : n ≠ 0) {j : ℕ}
    (hj : j ≤ s.grid.k) (v : Input) :
    MemLp (h.jet v s.surface j) n ((ν₀).restrict (h.safe j)) := by
  have hi := (h.initialJet_mem hw hn v).norm
  let a := ‖v.2.1.2.2‖ * s.reserve
  let b := 2*(1+amplification m)^j
  have ha : 0 ≤ a := by
    have := s.startTime_pos
    have := q.setup.bound
    unfold a reserve
    positivity
  have hb : 0 ≤ b := by have := amplification_nonneg m; unfold b; positivity
  have hM := hi.add (((memLp_const a).add hi).const_smul b)
  refine (hM.mono_measure Measure.restrict_le_self).mono' (h.jet_meas hw hj v) ?_
  filter_upwards [ae_restrict_of_ae (h.speed_bound hw v hj),ae_restrict_mem (h.safe_meas hj)]
    with z he hz
  have hd : h.jet v s.surface j z = h.initialJet v s.surface z + h.earlierJet j v z := by
    change _ = h.jet v s.surface 0 z + _
    rw [h.split_derivative j,h.split_derivative 0]
    simp only [Room.earlierJet,Finset.range_zero,Finset.sum_empty]
    abel
  rw [hd]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((he (h.safe_good hz)).trans ?_))
  exact mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left ha)) hb

end Gauge.Room
end Critical.Shield.Method.Vary
