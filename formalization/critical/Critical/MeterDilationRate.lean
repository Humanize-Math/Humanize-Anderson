import Critical.RollingTest
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The scale derivative of the Euclidean dilation, including the
boundary of its compact spatial support. -/
noncomputable section
namespace Critical.Shield.RollingNoise.Six
open PAM4D FixedMass MeasureTheory Set Topology Filter
open scoped FixedMass NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

variable (φ : UnitTorusMollifier) {a : ℝ} (ha : 0 < a)


def dilation (p : ℝ × Coordinates 4) := realMollifierDilation4 p.1 φ.φ p.2
def velocity (p : ℝ × Coordinates 4) := fderiv ℝ (dilation φ) p ((1:ℝ),0)

def pos := {p : ℝ × Coordinates 4 | 0 < p.1}

private theorem smooth : ContDiffOn ℝ 2 (dilation φ) pos := by
  have hc : ContDiff ℝ 2 φ.φ := φ.smooth.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))
  have h₁ : ContDiffOn ℝ 2 (fun z : ℝ × Coordinates 4 => z.1) pos :=
    contDiff_fst.contDiffOn
  have h₂ : ∀ z ∈ pos, (z.1:ℝ) ≠ 0 := fun _ hz => ne_of_gt hz
  exact ((h₁.pow 4).inv (fun z hz => pow_ne_zero _ (h₂ z hz))).mul
    (hc.comp_contDiffOn ((h₁.inv h₂).smul contDiff_snd.contDiffOn))

private theorem opened : IsOpen pos := isOpen_lt continuous_const continuous_fst

private theorem rate : ContDiffOn ℝ 1 (velocity φ) pos :=
  ((smooth φ).fderiv_of_isOpen opened (by norm_num)).clm_apply contDiffOn_const

private theorem off {p : ℝ × Coordinates 4} (hp : p ∈ pos)
    (hx : p.1 * φ.radius < ‖p.2‖) : dilation φ =ᶠ[𝓝 p] fun _ => 0 := by
  filter_upwards [opened.mem_nhds hp,
    (isOpen_lt (continuous_fst.mul continuous_const)
      continuous_snd.norm).mem_nhds (show p ∈ {x : ℝ × Coordinates 4 | x.1*φ.radius < ‖x.2‖}
        from hx)] with x hu hz
  exact realMollifierDilation4_support (show 0 < x.1 from hu) φ.support x.2 hz

theorem velocity_zero {p : ℝ × Coordinates 4} (hp : p ∈ pos)
    (hx : p.1 * φ.radius < ‖p.2‖) : velocity φ p = 0 := by
  rw [velocity,(off φ hp hx).fderiv_eq,fderiv_const_apply,ContinuousLinearMap.zero_apply]

theorem velocity_at {p : ℝ × Coordinates 4} (hp : 0 < p.1) :
    ContinuousAt (velocity φ) p :=
  (rate φ).continuousOn.continuousAt (opened.mem_nhds hp)

theorem derivative_at {x : ℝ} (hx : 0 < x) (z : Coordinates 4) :
    HasDerivAt (fun u => realMollifierDilation4 u φ.φ z) (velocity φ (x,z)) x := by
  have hp : (x,z) ∈ pos := hx
  have hf := ((smooth φ).differentiableOn (by norm_num) _ hp).differentiableAt
    (opened.mem_nhds hp)
  exact hf.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x z))

include ha in
theorem velocity_lip :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc a (1:ℝ) ×ˢ (univ : Set (Coordinates 4)), ∀ y ∈ Icc a (1:ℝ) ×ˢ (univ : Set (Coordinates 4)),
      dist (velocity φ x) (velocity φ y) ≤ K * dist x y := by
  let D := Icc a (1:ℝ) ×ˢ Metric.closedBall (0:Coordinates 4) φ.radius
  let E := Icc a (1:ℝ) ×ˢ (univ : Set (Coordinates 4))
  have hs : D ⊆ pos := fun _ h => ha.trans_le h.1.1
  have ht : IsCompact D := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨K,hK⟩ := ht.exists_bound_of_continuousOn
    (((rate φ).continuousOn_fderiv_of_isOpen opened le_rfl).mono hs)
  have hc : Convex ℝ E := (convex_Icc _ _).prod (convex_univ)
  have hd (p) (hp : p ∈ E) : ‖fderiv ℝ (velocity φ) p‖ ≤ max K 0 := by
    by_cases hz : φ.radius < ‖p.2‖
    · have he : velocity φ =ᶠ[𝓝 p] fun _ => 0 := by
        have hn : p.1 * φ.radius < ‖p.2‖ :=
          (mul_le_of_le_one_left φ.radius_nonneg hp.1.2).trans_lt hz
        filter_upwards [opened.mem_nhds (show p ∈ pos from ha.trans_le hp.1.1),
          (isOpen_lt (continuous_fst.mul continuous_const) continuous_snd.norm).mem_nhds
            (show p ∈ {x : ℝ × Coordinates 4 | x.1*φ.radius < ‖x.2‖} from hn)]
          with z hu h
        exact velocity_zero φ hu h
      rw [he.fderiv_eq,fderiv_const_apply,norm_zero]
      exact le_max_right _ _
    exact (hK p ⟨hp.1,Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact le_of_not_gt hz)⟩).trans
      (le_max_left _ _)
  refine ⟨max K 0,le_max_right _ _,?_⟩
  intro x hx y hy
  rw [dist_eq_norm,dist_eq_norm x]
  exact hc.norm_image_sub_le_of_norm_fderiv_le
    (fun p hp => ((rate φ).differentiableOn le_rfl p (ha.trans_le hp.1.1)).differentiableAt
      (opened.mem_nhds (ha.trans_le hp.1.1))) hd hy hx

end Critical.Shield.RollingNoise.Six
