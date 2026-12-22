import Critical.AlarmMarkedState

/-! Compact tests determine the full marked limit by a uniform
Lipschitz bound in the input. The scale of the earlier gap cancels
the inverse scale of the correction. -/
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

theorem iterated_outer {a : ℕ × ℕ → ℝ} {b : ℕ → ℝ} {c : ℝ}
    (hi : ∀ j, Tendsto (fun n => a (j,n)) atTop (𝓝 (b j)))
    (h : Tendsto a rareIteratedLimit (𝓝 c)) : Tendsto b atTop (𝓝 c) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [rareIteratedLimit_tendsto_iff.mp h (ε/2) (half_pos hε)] with j hj
  obtain ⟨n,h₀,h₁⟩ := (hj.and (Metric.tendsto_nhds.mp (hi j) (ε/2) (half_pos hε))).exists
  rw [dist_comm] at h₁
  exact (dist_triangle _ (a (j,n)) _).trans_lt (by linarith only [h₀,h₁])

theorem Earlier.bound_ratio {b : Window} {δ : ℝ} (y : Earlier b δ) (hd : 0 < δ)
    (f : EuclideanRealL2) :
    ‖y.output f‖ ≤ y.s/b.t/δ * ‖f‖ := by
  rw [Earlier.output_apply,Stage.response]
  refine (y.stage.R.le_opNorm _).trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr b.pos.le)]
  refine (mul_le_mul (y.stage.inverse_bound hd)
    (mul_le_mul_of_nonneg_left (b.lift_norm f) (inv_nonneg.mpr b.pos.le))
    (mul_nonneg (inv_nonneg.mpr b.pos.le) (norm_nonneg _))
    (div_pos y.stage.pos hd).le).trans_eq ?_
  ring

namespace Series
variable (x : Series v z)

theorem marked_norm (f : EuclideanRealL2) (j : ℕ) :
    Tendsto (fun n => ‖x.pastLift f (j,n)‖) atTop (𝓝 (Real.sqrt (x.mark f j))) := by
  have ht : Tendsto (fun n => ‖x.pastLift f (j,n)‖^2) atTop (𝓝 (x.mark f j)) :=
    (x.limits (j+1)).marked (x.earlier_input f j)
  simpa only [Real.sqrt_sq (norm_nonneg _)] using ht.sqrt

theorem mark_nonneg (f : EuclideanRealL2) (j : ℕ) : 0 ≤ x.mark f j :=
  ge_of_tendsto' ((x.limits (j+1)).marked (x.earlier_input f j)) fun _ => sq_nonneg _

theorem mark_change (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (f g : EuclideanRealL2) (j : ℕ) :
    |Real.sqrt (x.mark f j) - Real.sqrt (x.mark g j)| ≤ (10*q.setup.δ)⁻¹ * ‖f-g‖ := by
  let D := 10*q.setup.δ
  let r n := ((x.track n).level (j+1)).s/(v n).time
  have hd : 0 < D := mul_pos (by norm_num) q.setup.pos
  have ht : Tendsto (fun n => r n/D * ((x.scale j)⁻¹ * ‖f-g‖)) atTop
      (𝓝 (D⁻¹ * ‖f-g‖)) := by
    have hh := x.positive j
    convert ((x.ratio hj j).div_const D).mul_const ((x.scale j)⁻¹ * ‖f-g‖) using 2
    field_simp
    ring
  refine le_of_tendsto_of_tendsto' (((x.marked_norm f j).sub (x.marked_norm g j)).abs)
    ht fun n => ?_
  let y := (x.track n).level (j+1)
  refine (abs_norm_sub_norm_le _ _).trans ?_
  change ‖y.output (rareEuclideanCorrection (x.positive j) f) -
    y.output (rareEuclideanCorrection (x.positive j) g)‖ ≤ _
  rw [← map_sub,← map_sub]
  refine (y.bound_ratio hd _).trans (mul_le_mul_of_nonneg_left ?_
    (div_pos (div_pos y.stage.pos (windows v z n).pos) hd).le)
  exact ((rareEuclideanCorrection (x.positive j)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (rareEuclideanCorrection_norm_le _) (norm_nonneg _))

structure Marked (J : ℝ) where
  α : ℝ
  pos : 0 ≤ α
  μ : ℝ
  nonnegative : 0 ≤ μ
  upper : μ ≤ J
  tests : ∀ k : RareWeakPDETest,
    Tendsto (fun p => ‖x.perturbed pos k.asLp p‖^2) rareIteratedLimit (𝓝 (μ*‖k.asLp‖^2))

variable {x} {J : ℝ} (a : x.Marked J)

theorem Marked.compact (hr : ∀ n, (v n).p.Origin W φ L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hp : Tendsto (fun n => (windows v z n).L) atTop atTop)
    (hg : Matrices v) (k : RareWeakPDETest) :
    Tendsto (fun j => Real.sqrt (x.mark k.asLp j)) atTop
      (𝓝 (Real.sqrt a.μ * ‖k.asLp‖)) := by
  have h : Tendsto (fun p => ‖x.perturbed a.pos k.asLp p‖) rareIteratedLimit
      (𝓝 (Real.sqrt a.μ * ‖k.asLp‖)) := by
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul a.nonnegative]
      using (a.tests k).sqrt
  have hh : Tendsto (fun p => ‖x.pastLift k.asLp p‖) rareIteratedLimit
      (𝓝 (Real.sqrt a.μ * ‖k.asLp‖)) := by
    refine h.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun p => ?_)
      (show Tendsto (fun p => ‖x.perturbed a.pos k.asLp p-x.pastLift k.asLp p‖)
        rareIteratedLimit (𝓝 0) by simpa using (x.state_limit hr hj hp hg a.pos k).norm))
    rw [Real.dist_eq]
    exact abs_norm_sub_norm_le _ _
  exact iterated_outer (x.marked_norm k.asLp) hh

end Series
end Critical.Shield.Alarm

