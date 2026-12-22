import Critical.AnnulusFreeBridge

/-! A continuous representative of the deconvolved free heat column and
its complete discrete profile estimate at all permitted offsets. -/
noncomputable section
namespace Critical.Tangent.FreeSum.Weight
open PAM4D FixedMass MeasureTheory RealAxis
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance annularMeshIngressFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000

variable {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (h : 2*t ≤ r^2) (hu : r^2 ≤ 1) (a : HeatSymbol)

def span (r t : ℝ) := r^2/16-t/16 - (r^2/128+(r^2/512+r^2/512))

include h in
theorem span_lower : r^2/64 ≤ span r t := by unfold span; nlinarith
include hr h in
theorem span_pos : 0 < span r t := (show 0 < r^2/64 by positivity).trans_le (span_lower h)

def inbound (hr : 0 < r) (ht : 0 < t) (h : 2*t ≤ r^2) (hu : r^2 ≤ 1) (a : HeatSymbol)
    (y : UnitTorus) := ((r^4:ℝ):ℂ) • rescale ht h hu a (physicalHeatVector (span_pos hr h) y)

def profile (hr : 0 < r) (ht : 0 < t) (h : 2*t ≤ r^2) (hu : r^2 ≤ 1) (a : HeatSymbol)
    (y z : UnitTorus) := ⟪sampler hr z,smooth hr (smooth hr (inbound hr ht h hu a y))⟫_ℂ

theorem profile_cont (y : UnitTorus) : Continuous (profile hr ht h hu a y) :=
  (continuous_physicalHeatVector (L:=1) (show 0 < r^2/128 by positivity)).inner
    continuous_const

theorem profile_ae (y : UnitTorus) :
    profile hr ht h hu a y =ᵐ[(volume : Measure UnitTorus)]
      ⇑(((r^4:ℝ):ℂ) • rescale ht h hu a
        (physicalHeatVector (show 0 < r^2/16-t/16 by linarith) y)) := by
  let V := inbound hr ht h hu a y
  have hp : 0 < r^2/128 := by positivity
  have hq : 0 < r^2/512 := by positivity
  let D := smooth hr (smooth hr V)
  have he : torusFourierHeat (r^2/128) hp.le D = ((r^4:ℝ):ℂ) • rescale ht h hu a
      (physicalHeatVector (show 0 < r^2/16-t/16 by linarith) y) := by
    dsimp only [D,V,smooth,inbound]
    rw [map_smul,map_smul,map_smul,rescale_heat,rescale_heat,rescale_heat,
      physicalHeatVector_add hq,physicalHeatVector_add hq,physicalHeatVector_add hp]
    congr 3
    unfold span
    ring
  rw [← he]
  exact (physicalHeat_apply_eventuallyEq_inner hp D).symm

theorem column_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (h : 2*t ≤ r^2)
      (hu : r^2 ≤ 1) (a : HeatSymbol) (y : UnitTorus),
      ‖inbound hr ht h hu a y‖ ≤ C*r^2 := by
  obtain ⟨B,hB,hb⟩ := exists_physicalHeatVector_norm_le_inverse
  refine ⟨4*B*64,by positivity,?_⟩
  intro r t hr ht h hu a y
  rw [inbound,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ r^4)]
  have he := (rescale ht h hu a).le_opNorm (physicalHeatVector (span_pos hr h) y)
  have ha := (hb (span_pos hr h) (by unfold span; linarith) y).trans
    (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (span_lower h)) hB)
  exact (mul_le_mul_of_nonneg_left (he.trans
    (mul_le_mul (rescale_norm ht h hu a) ha (norm_nonneg _) (by norm_num))) (by positivity)).trans_eq
      (by field_simp; ring)

theorem profile_bound :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {n : ℕ} [NeZero n] {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
      (h : 2*t ≤ r^2) (hu : r^2 ≤ 1) (a : HeatSymbol), 1/(n:ℝ) ≤ r →
      ∀ x y : UnitTorus, Controlled r (fun i : Cell n => profile hr ht h hu a y (tile x i)) D := by
  obtain ⟨K,hK,hk⟩ := control
  obtain ⟨C,hC,hc⟩ := column_bound
  refine ⟨K*C,by positivity,?_⟩
  intro n _ r t hr ht h hu a hn x y
  exact hk hr (by nlinarith) hn x _ hC (hc hr ht h hu a y)

end Critical.Tangent.FreeSum.Weight
