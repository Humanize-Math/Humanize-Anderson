import Critical.RadialCompareReset

/-! The variance comparison is used at two different masses.
We need the clock error below 2.5 percent to preserve the strict
margin obtained from one more descent step. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ} {R c : ℝ} {x : Trajectory.Body} {j : ℕ} {t : ℝ}
open MeanPath
local notation "State" => Trajectory.Body



private theorem det_narrow :
    ∀ᶠ N : ℝ in atTop, ∀ x : State, ‖kinetic x‖ ≤ 1/Real.sqrt N →
      Real.sqrt (G x).det ∈ Ioo (127/128:ℝ) (129/128) := by
  let f (z : Lifts.MatrixData) := G (0,0,z)
  have hc : Continuous f := by
    refine continuous_matrix fun i j => ?_
    exact (continuous_G i j).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have he : f 0 = 1 := by ext i j; simp [f,G]
  have hb : (fun z => Real.sqrt (f z).det) ⁻¹' Ioo (127/128:ℝ) (129/128) ∈ 𝓝 0 :=
    hc.matrix_det.sqrt.continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (by rw [he,Matrix.det_one,Real.sqrt_one]; constructor <;> norm_num))
  obtain ⟨ε,hε,he'⟩ := Metric.mem_nhds_iff.mp hb
  have hs : Tendsto (fun N : ℝ => 1/Real.sqrt N) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply,Real.sqrt_inv,Real.sqrt_zero,one_div,id] using
      (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id).inv_tendsto_atTop.sqrt
  filter_upwards [hs.eventually (gt_mem_nhds hε)] with N hn
  intro x hx
  exact he' (show kinetic x ∈ Metric.ball 0 ε by
    rw [Metric.mem_ball,dist_zero_right]
    exact hx.trans_lt hn)

theorem clock_narrow (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (m : Method q.setup) :
    ∀ᶠ N in atTop, ∀ {B J : ℝ} (s : Gauge W φ m B N) {x : State},
      Trajectory.Body.Safe β J N x →
        |2*Real.pi^2/(s.sample x).i.variance-N| ≤ N/40 := by
  filter_upwards [det_narrow] with N hn
  intro B J s x h
  have he : (s.sample x).i.variance = x.2.1^2 :=
    congrArg (·^2) (values s.pos x h.toInside).2.1
  rw [he]
  obtain ⟨hl,hu⟩ := hn x h.small
  have hy : 0 ≤ 2*Real.pi^2/x.2.1^2 := by positivity
  have hp := s.pos
  have hc := (abs_le.mp (h.clock.trans (show 2*β/1000 ≤ 1/100 by
    linarith only [q.setup.short])))
  have hc₁ := (le_div_iff₀ hp).mp (show 99/100 ≤
    2*Real.pi^2/x.2.1^2 * Real.sqrt (G x).det/N by linarith only [hc.1])
  have hc₂ := (div_le_iff₀ hp).mp (show
    2*Real.pi^2/x.2.1^2 * Real.sqrt (G x).det/N ≤ 101/100 by linarith only [hc.2])
  exact abs_le.mpr ⟨by linarith only [hc₁,hp,mul_le_mul_of_nonneg_left hu.le hy],
    by linarith only [hc₂,hp,mul_le_mul_of_nonneg_left hl.le hy]⟩

theorem compare_narrow {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h₁ : |2*Real.pi^2/u - N| ≤ N/40) (h₂ : |2*Real.pi^2/v - N| ≤ N/40) :
    u ≤ 53/50*v := by
  have he : 2*Real.pi^2/v ≤ (53/50)*(2*Real.pi^2/u) := by
    linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).2,(abs_nonneg _).trans h₁]
  have hf : 2*Real.pi^2*u ≤ (53/50*v)*(2*Real.pi^2) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hv hu] at he
    linarith only [he]
  exact le_of_mul_le_mul_left (by rwa [mul_comm (53/50*v)] at hf)
    (show (0:ℝ) < 2*Real.pi^2 by positivity)

theorem preserve {u v a b d μ ν : ℝ} (hu : 0 < u) (hv : 0 < v) (hr : 0 < R)
    (h₁ : |2*Real.pi^2/u - N| ≤ N/40) (h₂ : |2*Real.pi^2/v - N| ≤ N/40)
    (h₀ : |a/u| ≤ 17/20*R) (ha : |a-d^2*μ| ≤ R/60*u)
    (hb : |b-d^2*ν| ≤ R/60*v) (hm : d^2*|ν-μ| ≤ (R/20)/4*v) : |b/v| ≤ R := by
  have hh := compare_narrow hu hv h₁ h₂
  rw [abs_div,abs_of_pos hu,div_le_iff₀ hu] at h₀
  rw [abs_div,abs_of_pos hv,div_le_iff₀ hv]
  have hw : |d^2*ν-d^2*μ| ≤ R/20/4*v := by
    rwa [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  rw [abs_sub_comm] at ha
  have hs := (abs_sub_le b (d^2*ν) a).trans
    (add_le_add hb ((abs_sub_le _ (d^2*μ) _).trans (add_le_add hw ha)))
  linarith only [hs,h₀,abs_sub_abs_le_abs_sub b a,mul_le_mul_of_nonneg_left hh hr.le,mul_pos hr hv]

end Critical.Shield.Method.Vary.Gauge
