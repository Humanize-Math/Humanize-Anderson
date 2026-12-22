import Critical.ShortProbeInput

/-! Scale-uniform localization of the two test vectors left after
peeling the ordinary heat. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

namespace Probe
open Shield.Alarm.Mass
open Shield.Alarm.OffBall

local notation "μ₀" => (volume : Measure UnitTorus)
variable {w : ℝ} (hw : 0 < w) (z : Record.Box)

open OffBall.Source
def second (w : ℝ) (z : Record.Box) : UnitTorusL2 :=
  ((Real.exp (span w^2) : ℝ):ℂ) • row (blend_cube z) (span w) 0

theorem solution_eq (h₁ : w ≤ 1) :
    ψ hw h₁ z = ((w^2:ℝ):ℂ) • heatStep hw (second w z) := by
  rw [solution hw z h₁,source,Complex.ofReal_mul,mul_smul,map_smul]
  rfl

def Local (w C γ : ℝ) (x : UnitTorus) (f : UnitTorusL2) :=
  ∀ᵐ u ∂μ₀, ‖f u‖ ≤ (C/w^4)*edge γ w x u

theorem scales : ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {w}, 0 < w → 2*w ≤ 1 → 4*Real.pi*w ≤ 1 →
    ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) {r : ℝ}, w/2 ≤ r → r ≤ 2*w →
      ∀ x : UnitTorus, Local w C γ x (row hG r x) := by
  obtain ⟨B,γ,hB,hγ,h⟩ := Gaussian.exponential
  refine ⟨16*B,γ/2,by positivity,by positivity,?_⟩
  intro w hw hu hm G hG r hl hr x
  have hp := (half_pos hw).trans_le hl
  have ht := (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2*Real.pi)).trans_eq
    (by ring : 2*Real.pi*(2*w) = 4*Real.pi*w)
  filter_upwards [value hG hp x] with u ha
  rw [ha]
  refine (h hG hp (hr.trans hu) (ht.trans hm) u x).trans ?_
  have hd : dist x u/(2*w) ≤ dist x u/r :=
    div_le_div_of_nonneg_left dist_nonneg hp hr
  have he : B/r^4 ≤ 16*B/w^4 :=
    (div_le_div_of_nonneg_left hB (by positivity) (pow_le_pow_left₀ (by positivity) hl 4)).trans_eq
      (by field_simp; ring)
  refine mul_le_mul he (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  rw [dist_comm u x]
  exact (mul_le_mul_of_nonpos_left hd (neg_nonpos.mpr hγ.le)).trans_eq (by ring)

theorem bounds :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {w} (hw : 0 < w), 2*w ≤ 1 → 4*Real.pi*w ≤ 1 →
      ∀ z : Record.Box, Local w C γ 0 (second w z) ∧
        ∀ x, Local w C γ x (probe hw z x) := by
  obtain ⟨C,γ,hC,hγ,h⟩ := scales
  refine ⟨Real.exp 1*C,γ,by positivity,hγ,?_⟩
  intro w hw hu hm z
  constructor
  · have hl : w/2 ≤ span w := (sq_le_sq₀ (by positivity) (span_pos hw).le).mp
      (by rw [span_sq]; nlinarith only [sq_nonneg w])
    have hr : span w ≤ 2*w := (sq_le_sq₀ (span_pos hw).le (by positivity)).mp
      (by rw [span_sq]; nlinarith only [sq_nonneg w])
    filter_upwards [h hw hu hm (blend_cube z) hl hr 0,Lp.coeFn_smul ((Real.exp (span w^2):ℝ):ℂ)
      (row (blend_cube z) (span w) 0)] with u he ht
    rw [second,ht,Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul (Real.exp_le_exp.mpr (pow_le_one₀ (span_pos hw).le (hr.trans hu)))
      he (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
  intro x
  rw [probe_row hw z]
  filter_upwards [h hw hu hm z.cube le_rfl (by linarith only [hw]) x] with u he
  refine he.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity))
    (Real.exp_pos _).le)
  exact le_mul_of_one_le_left hC (Real.one_le_exp zero_le_one)

end Probe
end Critical.ShortTest.ShortAt
