import Critical.TransitFrozenLevel
import Critical.TransitFrozenMeas

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFrozenIntegralInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 205000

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
open Frozen.Reference (insertion)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "r₀" => Real.sqrt τ

private theorem graph_insert (v : Input) (D : Op) :
    Continuous (fun f => insertion v D (Graph.ofSource f)) := by
  let L := (kineticJet v.2.1).comp Graph.ofSource
  have hh (f : UnitTorusL2) : ‖L f‖ ≤ 4*‖kinetic v.2.1‖*‖f‖ := by
    have hu : torusFreeGenerator 1 (Graph.ofSource f) = f := by
      simpa only [bareDomainOperator,Complex.ofReal_one,sub_self,zero_smul,add_zero]
        using Graph.bare_ofSource f
    exact (kineticJet_bound v.2.1 _).trans_eq (by rw [hu])
  have hg : Continuous (fun f => (Graph.ofSource f : UnitTorusL2)) :=
    (bareGreen 1 zero_lt_one).continuous
  exact (L.mkContinuous _ hh).continuous.add (D.continuous.comp hg)

theorem frozen_response_meas (hj : j < s.grid.k) (z : ℕ → Ω) (v : Input) (D : Op) :
    Measurable (h.frozenVectorRate j z v D) := by
  have hp := formPrice_nonneg (s.grid.pos (j+1)) (hd₀) (div_nonneg q.setup.bound s.startTime_pos.le) v D
  refine measurable_pi_lambda _ fun i => ?_
  exact Local.derivative_measurable (h.frozenStage j) (restore W z) (m.C*(⌊A⌋₊:ℝ)*(r₀))
    _ (s.grid.pos (j+1)) (hd₀) (h.frozen_sensor hj (restore W z))
      (Frozen.Reference.relative h hj z h.frozen_above v D) hp (graph_insert v D)
      ((m.probes (r₀)).measurable i)

private theorem decision_continuous {n : ℕ} [NeZero n] (H : ℝ) :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      fderiv ℝ (first H) (score p.1) (fderiv ℝ score p.1 p.2)) :=
  (((first_smooth H).continuous_fderiv (by simp)).comp
    (score_smooth.continuous.comp continuous_fst)).clm_apply
      (((score_smooth.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd)

private theorem partial_apply {Z X : Type} [MeasurableSpace Z] [MeasurableSpace X] (z : Z)
    (f : Z → X → ℝ) (hf : Measurable (fun p : Z × X => f p.1 p.2)) : Measurable (f z) :=
  hf.comp measurable_prodMk_left

private theorem partial_read {Z : Type} [MeasurableSpace Z] (b : Sample Z) (z : Z)
    (a : RealAxis.HeatSymbol) (t r : ℝ) (p : UnitTorus → UnitTorusL2) (hp : Measurable p) :
    Measurable (fun x => Local.reading a (b.A z) t (testing r x) (p x)) :=
  partial_apply z (fun y x => Local.reading a (b.A y) t (testing r x) (p x))
    (Local.measurable b a t r p hp)

private theorem vector_read {Z : Type} [MeasurableSpace Z] (b : Sample Z) (z : Z)
    (a : RealAxis.HeatSymbol) (t r : ℝ) (p : Probes) :
    Measurable (fun x i => Local.reading a (b.A z) t (testing r x) (p.p i x)) :=
  measurable_pi_lambda _ fun i => partial_read b z a t r _ (p.measurable i)

private theorem pair_meas {U : Type} [MeasurableSpace U] (F : U → U → ℝ)
    (hf : Measurable (fun p : U × U => F p.1 p.2))
    (f g : UnitTorus → U) (hu : Measurable f) (hv : Measurable g) :
    Measurable (fun x => F (f x) (g x)) :=
  hf.comp (hu.prodMk hv)

private theorem decision_meas {n : ℕ} [NeZero n] (H : ℝ)
    (f g : UnitTorus → Fin n → ℝ) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => fderiv ℝ (first H) (score (f x)) (fderiv ℝ score (f x) (g x))) :=
  pair_meas (fun u v => fderiv ℝ (first H) (score u) (fderiv ℝ score u v))
    (decision_continuous H).measurable f g hf hg

theorem frozen_profile_meas (z : ℕ → Ω) : Measurable (h.frozenVector j z) :=
  vector_read (h.frozenStage j) (restore W z) (decisionMatrix) τ
    (m.C*(⌊A⌋₊:ℝ)*(r₀)) (m.probes (r₀))

theorem frozen_output_meas (hj : j < s.grid.k) (z : ℕ → Ω) (v : Input) (D : Op) :
    Measurable (h.frozenOutputRate j z v D) :=
  decision_meas m.H (h.frozenVector j z) (h.frozenVectorRate j z v D)
    (h.frozen_profile_meas (j:=j) z) (h.frozen_response_meas hj z v D)

/-- The mask derivative is integrable in the observation center for each
input sample and every bounded perturbation, without restricting the noise law. -/
theorem frozen_integrable (hj : j < s.grid.k) (z : ℕ → Ω) (v : Input) (D : Op) :
    Integrable (fun y => h.frozenOutputRate j z v D y • m.d.sectionAt
      (Real.sqrt_pos.mpr (s.grid.pos (j+1))) y) volume := by
  let hr := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  have hc : Continuous (m.d.sectionAt hr) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (m.d.continuous hr).comp continuous_swap
  obtain ⟨C,hC,hb⟩ := h.frozen_output_bound hj z v D
  have hh := (h.frozen_output_meas hj z v D).aestronglyMeasurable (μ:=volume)
  refine (integrable_const (C*‖m.d.kernel hr‖)).mono' (hh.smul hc.aestronglyMeasurable) ?_
  filter_upwards with y
  refine (norm_smul_le (h.frozenOutputRate j z v D y) (m.d.sectionAt hr y)).trans ?_
  refine mul_le_mul (hb y) ?_ (norm_nonneg _) hC
  exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => (m.d.kernel hr).norm_coe_le_norm (x-y)

end Room

end Gauge
end Critical.Shield.Method.Vary
