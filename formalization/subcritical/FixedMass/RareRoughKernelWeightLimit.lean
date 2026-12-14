import FixedMass.RareRoughPolyChart
import FixedMass.RareRayleighDilationBall
import FixedMass.PhysicalRoughEvent

/-! The actual rough weight is preserved at fixed points of the
centered expanding-torus chart. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem dist_rareRoughCellProjection_eq {r : ℝ} (hr : 0 ≤ r)
    (z : UnitTorus) (x y : Coordinates 4) (hSmall : r*dist x y < 1/2) :
    dist (rareRoughCellProjection r z x) (rareRoughCellProjection r z y) = r*dist x y := by
  let w := r • (x-y)
  have hw : ‖w‖ = r*dist x y := by
    rw [show w = r • (x-y) from rfl,norm_smul,Real.norm_of_nonneg hr,dist_eq_norm]
  have hCell : w ∈ centeredFundamentalCell4 1 := by
    intro i _
    have hW : ‖w‖ < 1/2 := by rw [hw]; exact hSmall
    have hi := (norm_le_pi_norm w i).trans_lt hW
    change |w i| < 1/2 at hi
    exact ⟨by simpa only [neg_div] using (abs_lt.mp hi).1.le,(abs_lt.mp hi).2⟩
  have hSub : torusProjection4 1 (r • x) - torusProjection4 1 (r • y) = torusProjection4 1 w := by
    ext i
    change ((r*x i : ℝ):AddCircle (1:ℝ)) - ((r*y i : ℝ):AddCircle (1:ℝ)) =
      ((r*(x i-y i) : ℝ):AddCircle (1:ℝ))
    rw [← AddCircle.coe_sub,mul_sub]
  have hDist : dist (torusProjection4 1 (r • x)) (torusProjection4 1 (r • y)) =
      dist (torusProjection4 1 (r • x)-torusProjection4 1 (r • y)) 0 := by
    simpa only [sub_self] using (dist_sub_right (torusProjection4 1 (r • x))
      (torusProjection4 1 (r • y)) (torusProjection4 1 (r • y))).symm
  rw [rareRoughCellProjection,rareRoughCellProjection,dist_add_left,hDist,hSub,
    rareCenteredProjection_dist_zero 1 hCell,hw]

theorem tendsto_physicalRoughKernelEnvelope_of_scaledKernel
    {α η : ℝ} (hα : 0 < α) (hη : 0 < η) (r ρ : ℕ → ℝ)
    (hr : ∀ n, 0 < r n) (hρ : ∀ n, 0 < ρ n)
    (hr₀ : Tendsto r atTop (𝓝 0)) (hRel : Tendsto (fun n => ρ n/r n) atTop (𝓝 η))
    (z : ℕ → UnitTorus) (V : ℕ → UnitTorusOperator) (x y : Coordinates 4) (v : ℂ)
    (hKernel : Tendsto (fun n => ((r n)^6 : ℝ) • physicalHeatSmoothedKernel
        (mul_pos hα (sq_pos_of_pos (hρ n))) (V n)
        (rareRoughCellProjection (r n) (z n) x,rareRoughCellProjection (r n) (z n) y))
      atTop (𝓝 v)) :
    Tendsto (fun n => physicalRoughKernelEnvelope (mul_pos hα (sq_pos_of_pos (hρ n))) (ρ n)
      (V n) (rareRoughCellProjection (r n) (z n) x) (rareRoughCellProjection (r n) (z n) y))
      atTop (𝓝 (η^6*(1+dist x y/η)^16*‖v‖)) := by
  have hTiny : ∀ᶠ n in atTop, r n*dist x y < 1/2 := by
    have h := hr₀.mul_const (dist x y)
    rw [zero_mul] at h
    exact h.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  have hWeight := ((tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := dist x y)).div hRel hη.ne')).pow 16
  refine (((hRel.pow 6).mul hWeight).mul hKernel.norm).congr' ?_
  filter_upwards [hTiny] with n hn
  dsimp only [physicalRoughKernelEnvelope,Pi.div_apply]
  rw [dist_rareRoughCellProjection_eq (hr n).le _ _ _ hn,norm_smul,Real.norm_of_nonneg (by positivity)]
  have he : dist x y / (ρ n / r n) = r n*dist x y/ρ n := by
    field_simp [(hr n).ne',(hρ n).ne']
    ring
  rw [he,div_pow]
  field_simp [(hr n).ne']
  ring

end FixedMass
