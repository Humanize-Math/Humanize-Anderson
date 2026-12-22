import PaperAlignment.FormUnitCompact

/-! Strong convergence of the rescaling maps for moving radii. -/
noncomputable section
namespace Critical.Form.Units
open FixedMass PAM4D MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3000

variable {a b t : ℝ} (ha : 0 < a)
local notation "μ" => (volume : Measure (Coordinates 4))



private theorem approximate (f : EuclideanRealL2) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : Coordinates 4 → ℝ) (hLp : MemLp g 2 volume),
      Continuous g ∧ HasCompactSupport g ∧ ‖f-hLp.toLp g‖ < ε := by
  have hε₂ : 0 < ε/2 := half_pos hε
  obtain ⟨g,hg,hNorm,hc,hLp⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le
    (by decide : (2 : ℝ≥0∞) ≠ ⊤) (ENNReal.ofReal_ne_zero_iff.mpr hε₂)
  refine ⟨g,hLp,hc,hg,?_⟩
  have hAE : ⇑(f-hLp.toLp g) =ᵐ[(volume : Measure (Coordinates 4))] ⇑f - g := by
    filter_upwards [Lp.coeFn_sub f (hLp.toLp g),hLp.coeFn_toLp] with x h₁ h₂
    rw [h₁,Pi.sub_apply,Pi.sub_apply,h₂]
  rw [Lp.norm_def,eLpNorm_congr_ae hAE]
  refine ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm).trans_eq (ENNReal.toReal_ofReal hε₂.le)).trans_lt ?_
  exact half_lt_self hε



variable {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)

theorem at_one (h : Tendsto r atTop (𝓝 1)) (f : H) :
    Tendsto (fun n => dilate (hr n) f) atTop (𝓝 f) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hε₃ : 0 < ε/3 := by positivity
  obtain ⟨g,hLp,hg,hc,hNear⟩ := approximate f hε₃
  let v := hLp.toLp g
  have hLim := compact hr h g hg hc hLp
  filter_upwards [Metric.tendsto_nhds.mp hLim (ε/3) hε₃] with n hn
  let P := dilate (hr n)
  have h₁ : dist (P f) (P v) = ‖f-v‖ := by rw [P.dist_map,dist_eq_norm]
  have h₂ : dist v f = ‖f-v‖ := by rw [dist_comm,dist_eq_norm]
  have hTri := dist_triangle (P f) (P v) f
  have hTri' := dist_triangle (P v) v f
  change dist (P v) v < ε/3 at hn
  change ‖f-v‖ < ε/3 at hNear
  change dist (P f) f < ε
  linarith only [h₁,h₂,hTri,hTri',hn,hNear]

theorem strong (h : Tendsto r atTop (𝓝 a)) (f : H) :
    Tendsto (fun n => dilate (hr n) f) atTop (𝓝 (dilate ha f)) := by
  have h₀ : Tendsto (fun n => a⁻¹ * r n) atTop (𝓝 1) := by
    simpa only [inv_mul_cancel₀ ha.ne'] using h.const_mul a⁻¹
  have h₁ := at_one (fun n => mul_pos (inv_pos.mpr ha) (hr n)) h₀ f
  refine ((dilate ha).continuous.continuousAt.tendsto.comp h₁).congr' (.of_forall fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [← compose (inv_pos.mpr ha) (hr n),dilate_inv]

end Critical.Form.Units
