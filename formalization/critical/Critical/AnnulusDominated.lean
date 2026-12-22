import Critical.AnnulusClipping

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Clipping
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularDominatedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
variable {Ω : Type} [MeasurableSpace Ω] {v R : Ω → Operator} {K : ℝ} {a L : Operator}






local notation "μ" => (volume : Measure UnitTorus)


private theorem square (v : UnitTorusL2) : Integrable (fun x => ‖v x‖^2) μ :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp v).1).mp (Lp.memLp v)

theorem dominated {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {V : ι → UnitTorusL2} {F : ι → UnitTorus → ℂ} {d : UnitTorusL2}
    (hV : ∀ i, ⇑(V i) =ᵐ[μ] F i) {G : UnitTorus → ℝ} (hG : Integrable G μ)
    (hb : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖F i x‖^2 ≤ G x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) l (𝓝 (d x))) :
    Tendsto V l (𝓝 d) := by
  let B i x := ‖F i x - d x‖^2
  have he (i) : (fun x => ‖(V i - d : UnitTorusL2) x‖^2) =ᵐ[μ] B i := by
    filter_upwards [Lp.coeFn_sub (V i) d,hV i] with x hx hx'
    rw [hx,Pi.sub_apply,hx']
  have hi : ∀ᶠ i in l, AEStronglyMeasurable (B i) μ :=
    .of_forall fun i => ((square (V i-d)).congr (he i)).aestronglyMeasurable
  have ha := (hG.add (square d)).const_mul 2
  have hm : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖B i x‖ ≤ 2*(G x+‖d x‖^2) := by
    filter_upwards [hb] with i h
    filter_upwards [h] with x hx
    dsimp [B]
    rw [abs_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (F i x) (d x)) 2).trans ?_
    nlinarith only [hx,sq_nonneg (‖F i x‖ - ‖d x‖)]
  have hu : ∀ᵐ x ∂μ, Tendsto (fun i => B i x) l (𝓝 0) := by
    filter_upwards [ht] with x hx
    simpa [B]
      using ((hx.sub (tendsto_const_nhds (x:=d x))).norm.pow 2)
  have hh := tendsto_integral_filter_of_dominated_convergence (f:=fun _ => 0) _ hi hm ha hu
  rw [integral_zero] at hh
  have hn : Tendsto (fun i => ‖V i - d‖^2) l (𝓝 0) := by
    refine hh.congr' (.of_forall fun i => ?_)
    exact (integral_congr_ae (he i).symm).trans (complexL2_integral_norm_sq _)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using hn.sqrt

end Critical.Shield.Method.Vary.Gauge.Clipping
