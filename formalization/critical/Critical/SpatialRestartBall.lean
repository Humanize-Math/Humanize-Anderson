import Critical.SpatialRestartTorus
import Critical.TransitHeatAction

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Set Shot Shot.Backheat
open scoped FixedMass
local instance spatialRestartBallFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "PT" => UnitTorus × UnitTorus

/-- A deterministic conversion of the two pulse bound into a local
quadratic bound. The factor is a four-volume, uniform in the center. -/
theorem restart_energy {R r t D : ℝ} (ht : 0 < t) (T : UnitTorusOperator)
    (hR : 0 < R) (hr : 0 < r) (hD : 0 ≤ D) {x y : UnitTorus}
    (hy : dist y x + 4*r < R)
    (h : ∀ p ∈ probeWindow x R, ‖Tangent.Reading.report ht T p‖ ≤ D) :
    Real.sqrt (localEnergy (warm_pos ht) T y r) ≤ (2*R)^4*(D/t^3) := by
  let c := LocalAverage.cutoff y (2*r)
  let K := physicalHeatSmoothedKernel (warm_pos ht) T
  let F (p : PT) := (c p.1)^2 * ((c p.2)^2 * ‖K p‖^2)
  have he : Integrable F (ν₂) :=
    (((c.continuous.comp continuous_fst).pow 2).mul
      (((c.continuous.comp continuous_snd).pow 2).mul
        ((continuous_physicalHeatSmoothedKernel (warm_pos ht) T).norm.pow 2))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let S := probeWindow x R
  have hoff (a) (ha : a ∉ Metric.ball x R) : c a = 0 := by
    have hu : R ≤ dist a x := le_of_not_gt (fun hm => ha (Metric.mem_ball.mpr hm))
    exact LocalAverage.cutoff_off y (by positivity) a
      (by linarith only [dist_triangle a y x,hy,hu])
  have hu : S.indicator F = F := by
    ext p
    by_cases h : p ∈ S
    · exact indicator_of_mem h _
    rw [indicator_of_not_mem h]
    by_cases h₁ : p.1 ∈ Metric.ball x R
    · have h₂ : p.2 ∉ Metric.ball x R := fun h₂ => h ⟨h₁,h₂⟩
      simp only [F,hoff _ h₂,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,mul_zero]
    simp only [F,hoff _ h₁,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul]
  have hb : ∫ p in S, F p ∂(ν₂) ≤ ∫ _ in S, (D/t^3)^2 ∂(ν₂) := by
    refine integral_mono_ae he.integrableOn (integrable_const _) ?_
    filter_upwards [ae_restrict_mem (probeWindow_meas (R:=R) x)] with p hp
    have hh := h p hp
    rw [Tangent.Reading.report,norm_mul,Complex.norm_real,Real.norm_of_nonneg
      (pow_nonneg ht.le 3),mul_comm] at hh
    have h₁ (u) : (c u)^2 ≤ 1 :=
      pow_le_one₀ (LocalAverage.cutoff_range _ _ _).1 (LocalAverage.cutoff_range _ _ _).2
    exact (mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (h₁ _)).trans
      ((mul_le_of_le_one_left (sq_nonneg _) (h₁ _)).trans
        (pow_le_pow_left₀ (norm_nonneg _) ((le_div_iff₀ (pow_pos ht 3)).mpr hh) 2))
  rw [←integral_indicator (probeWindow_meas (R:=R) x),hu,integral_const,smul_eq_mul] at hb
  refine (Real.sqrt_le_sqrt hb).trans ?_
  rw [Real.sqrt_mul measureReal_nonneg,Real.sqrt_sq (by positivity)]
  exact mul_le_mul_of_nonneg_right (probeWindow_mass x hR) (by positivity)

end Critical.Shield.Method.Vary.Gauge.Board
