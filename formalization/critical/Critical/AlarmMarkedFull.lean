import Critical.AlarmMarkedDense

/-! The selected second moment for general L² inputs is a consequence
of its diagonal limit on compact smooth tests. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}

namespace Series
variable {x : Series v z} {J : ℝ} (a : x.Marked J)

theorem Marked.dense (hr : ∀ n, (v n).p.Origin W φ L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hp : Tendsto (fun n => (windows v z n).L) atTop atTop)
    (hg : Matrices v) (f : EuclideanRealL2) :
    Tendsto (fun j => Real.sqrt (x.mark f j)) atTop (𝓝 (Real.sqrt a.μ * ‖f‖)) := by
  let C := (10*q.setup.δ)⁻¹
  have hc : 0 < C := inv_pos.mpr (mul_pos (by norm_num) q.setup.pos)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd : 0 < C + Real.sqrt a.μ := add_pos_of_pos_of_nonneg hc (Real.sqrt_nonneg _)
  obtain ⟨k,hk⟩ := denseRange_rareWeakPDETest_asLp.exists_dist_lt f
    (div_pos (half_pos hε) hd)
  rw [dist_eq_norm,lt_div_iff₀ hd,mul_comm,add_mul] at hk
  filter_upwards [Metric.tendsto_nhds.mp (a.compact hr hj hp hg k) _ (half_pos hε)] with j hj'
  have hu : dist (Real.sqrt (x.mark f j)) (Real.sqrt (x.mark k.asLp j)) ≤
      C * ‖f-k.asLp‖ := by
    rw [Real.dist_eq]
    exact x.mark_change hj f k.asLp j
  have hv : dist (Real.sqrt a.μ * ‖k.asLp‖) (Real.sqrt a.μ * ‖f‖) ≤
      Real.sqrt a.μ * ‖f-k.asLp‖ := by
    rw [dist_comm,Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (Real.sqrt_nonneg _)
  have he := dist_triangle (Real.sqrt (x.mark f j)) (Real.sqrt (x.mark k.asLp j))
    (Real.sqrt a.μ * ‖f‖)
  have he' := dist_triangle (Real.sqrt (x.mark k.asLp j)) (Real.sqrt a.μ * ‖k.asLp‖)
    (Real.sqrt a.μ * ‖f‖)
  linarith only [hu,hv,he,he',hj',hk]

theorem Marked.limit (hr : ∀ n, (v n).p.Origin W φ L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hp : Tendsto (fun n => (windows v z n).L) atTop atTop)
    (hg : Matrices v) (f : EuclideanRealL2) :
    Tendsto (x.mark f) atTop (𝓝 (a.μ * ‖f‖^2)) := by
  have he := (a.dense hr hj hp hg f).pow 2
  simp only [Real.sq_sqrt (x.mark_nonneg f _),mul_pow,Real.sq_sqrt a.nonnegative] at he
  exact he

end Series
end Critical.Shield.Alarm

