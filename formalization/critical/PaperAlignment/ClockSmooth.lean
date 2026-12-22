import PaperAlignment.ClockUniform

/-! A differentiable extension at the identity suffices on the working
matrix range. Its germ away from the identity is not fixed by clockid. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Chart FixedMass TwoLoop Body Modes Lifts
open scoped FixedMass Topology ContDiff
set_option maxHeartbeats 320000

def ClockEstimate (φ : UnitTorusMollifier) (C : MatrixData → ℝ) :=
  ∃ K₀ : ℝ, ∀ K ≥ K₀, ∀ δ ∈ Ioc (0:ℝ) (1/100), ∃ D : ℝ,
    ∀ᶠ N in atTop, ∀ {L β J : ℝ} {x : Body} {e : Endpoint},
      N ≤ L → L ≤ 4*N → β ≤ 1 → Body.Safe β J L x → Body.AtPoint e L x →
      LowerReading φ e x K N δ →
      |clockError e x L (C (entries (Body.G x)))| ≤ D * N^(-δ)

theorem clock_extension (φ : UnitTorusMollifier) :
    ∃ b : ℝ, ∀ C : MatrixData → ℝ, C 0 = b → DifferentiableAt ℝ C 0 →
      ClockEstimate φ C := by
  obtain ⟨b,K₀,h⟩ := clock_uniform φ
  refine ⟨b,?_⟩
  intro C hc hd
  obtain ⟨A,hA,hv⟩ := hd.isBigO_sub.exists_pos
  obtain ⟨r,hr,hf⟩ := Metric.eventually_nhds_iff.mp hv.bound
  refine ⟨K₀,?_⟩
  intro K hK δ hδ
  refine ⟨Endpoint.charge (max K 128) + A,?_⟩
  have ht : Tendsto (fun N : ℝ => 1 / Real.sqrt N) atTop (𝓝 0) :=
    by
      simp_rw [Real.sqrt_eq_rpow]
      exact tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
  filter_upwards [h K hK δ hδ,ht.eventually (gt_mem_nhds hr),
    eventually_ge_atTop (1:ℝ)] with N hn hn' hN
  intro L β J x e hl hu hb hx he hw
  have hp := zero_lt_one.trans_le hN
  have hm : ‖kinetic x‖ ≤ 1 / Real.sqrt N :=
    hx.small.trans (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hp) (Real.sqrt_le_sqrt hl))
  have hr' := hf (y := kinetic x) (by rw [dist_zero_right]; exact hm.trans_lt hn')
  simp only [sub_zero, Real.norm_eq_abs,hc] at hr'
  have ht' : 1 / Real.sqrt N ≤ N^(-δ) := by
    rw [Real.sqrt_eq_rpow,one_div,← Real.rpow_neg hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hδ.2])
  have hg := hr'.trans (mul_le_mul_of_nonneg_left (hm.trans ht') hA.le)
  rw [entries_G,add_mul]
  have hw' := hn hl hu hb hx he hw
  rw [show clockError e x L (C (kinetic x)) =
    clockError e x L b - (C (kinetic x)-b) by unfold clockError; ring]
  exact (abs_sub _ _).trans (add_le_add hw' hg)

theorem clock (φ : UnitTorusMollifier) :
    ∃ C : MatrixData → ℝ, ContDiff ℝ ∞ C ∧ ClockEstimate φ C := by
  obtain ⟨b,hb⟩ := clock_extension φ
  exact ⟨fun _ => b,contDiff_const,hb _ rfl (differentiableAt_const _)⟩

end Critical.Trajectory
