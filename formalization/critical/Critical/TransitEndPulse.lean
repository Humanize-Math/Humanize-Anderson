import Critical.TransitPointHeat
import Critical.AlarmPulseSelect

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitEndPulseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

private def pulseBudget (v : Pulse) :=
  (‖v.euclidean v.γ‖ / 2)⁻¹ * Real.sqrt (∫ x, v.p x ^ 2)

private theorem before_pulse (v : Pulse) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ {τ : ℝ} (hτ : 0 < τ), τ ≤ v.γ*w^2 →
      ∀ unit y, Prefilter hτ (pulseBudget v) 0 (PulseLimit.chosen v unit w y) := by
  let c := ‖v.euclidean v.γ‖
  have hc : 0 < c := v.euclidean_pos v.time.le
  have hl : Tendsto (fun w : ℝ => ‖v.raw w‖) (𝓝[>] 0) (𝓝 c) := by
    simpa only [Pulse.torus_raw] using v.norm_limit v.γ
  have hs : ∀ᶠ w : ℝ in 𝓝[>] 0, w*v.δ < 1/2 :=
    (((continuous_id.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (show (0:ℝ)*v.δ < 1/2 by norm_num))) :
      ∀ᶠ w in 𝓝 (0:ℝ), w*v.δ < 1/2).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hs,hl.eventually
    (lt_mem_nhds (show c/2 < c by linarith))] with w hw hr h τ hτ ht unit y
  have hw' : 0 < w := hw
  have hm := mul_pos v.time (sq_pos_of_pos hw')
  let u := torusTranslationIsometry y (v.periodized hw')
  have he : torusFourierHeat _ hm.le u = torusTranslationIsometry y (v.raw w) := by
    rw [Pulse.raw,dif_pos hw']
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    unfold u
    rw [torusFourierHeat_repr,Stay.repr_shift,Stay.repr_shift,torusFourierHeat_repr,mul_assoc]
  let a := if unit then ‖v.raw w‖ else c
  have ha : c/2 ≤ a := by
    unfold a
    split
    · exact le_of_lt h
    · exact half_le_self hc.le
  have hpos := (half_pos hc).trans_le ha
  have hx : PulseLimit.chosen v unit w y =
      torusFourierHeat _ hm.le (((a⁻¹:ℝ):ℂ) • u) := by
    rw [map_smul,he,← map_smul]
    cases unit <;> rfl
  rw [hx]
  refine (heat_prefilter hτ hm ht _).mono ?_ le_rfl
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  unfold u pulseBudget
  rw [LinearIsometryEquiv.norm_map,← v.periodized_norm_sq hw' hr,
    Real.sqrt_sq (norm_nonneg _)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa only [one_div] using one_div_le_one_div_of_le (half_pos hc) ha

/-- Both the Euclidean and torus normalized probes have uniformly bounded
preimages at any sufficiently small fraction of their squared radius. -/
theorem pulse_preimages (d : Alarm.Family m) :
    ∃ γ C : ℝ, 0 < γ ∧ 0 ≤ C ∧ ∀ᶠ w : ℝ in 𝓝[>] 0,
    ∀ {τ : ℝ} (hτ : 0 < τ), τ ≤ γ*w^2 →
      ∀ i y, Prefilter hτ C 0 ((m.probes w).p i y) := by
  obtain ⟨unit,hu⟩ := d.identify
  letI : NeZero d.d := d.pos
  let I := Fin (Pulse.size d.d)
  letI : Nonempty I := ⟨⟨0,Pulse.size_pos _⟩⟩
  let v : I → Pulse := Pulse.orbit d.u
  let k := fun i => (v i).γ
  let p := fun i => pulseBudget (v i)
  have hn : ∀ i, 0 ≤ p i := fun i => by unfold p pulseBudget; positivity
  obtain ⟨l,_,hl⟩ := Finset.exists_min_image (Finset.univ : Finset I) k Finset.univ_nonempty
  refine ⟨k l,∑ i, p i,(v l).time,Finset.sum_nonneg (fun i _ => hn i),?_⟩
  have hp := eventually_all.mpr (fun i => before_pulse (v i))
  filter_upwards [hp] with w hw τ hτ ht i y
  obtain ⟨j,hj⟩ := hu w i y
  rw [hj]
  exact (hw j hτ (ht.trans (mul_le_mul_of_nonneg_right (hl j (Finset.mem_univ _))
    (sq_nonneg _))) unit y).mono (Finset.single_le_sum (fun i _ => hn i)
      (Finset.mem_univ j)) le_rfl


end Gauge
end Critical.Shield.Method.Vary
