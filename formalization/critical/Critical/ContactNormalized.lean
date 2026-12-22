import Critical.ContactEnvelope

/-! Build the actual spatial kernel with row and column masses at
most one and the row information used by the correctors. -/
noncomputable section
namespace Critical.Stay.Source
open PAM4D FixedMass MeasureTheory
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 320000

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}
  {V : Ω → UnitTorus × UnitTorus → ℂ} {g : ℝ}


namespace Envelope
variable {K : ℝ} (e : Envelope Q V g K) (hg : 0 < g)

include hg

theorem norm_u {D : ℝ} (hd : 0 ≤ D) (hb : ∀ x z, ‖V x z‖ ≤ D) (x : Ω)
    (z : UnitTorus × UnitTorus) : ‖e.u x z‖ ≤ D*(1+e.L)/g := by
  rw [e.magnitude hg,div_le_div_iff₀ (mul_pos (e.positive hg z) hg) hg,
    mul_assoc D, e.scale hg]
  exact mul_le_mul (hb x z) (le_add_of_nonneg_right (e.pos z)) hg.le hd

def build {d : Modes.Sample Ω} {S : ℝ} (b : Source Q d S)
    (hm : Measurable (Function.uncurry V))
    {D : ℝ} (hd : 0 ≤ D) (hb : ∀ x z, ‖V x z‖ ≤ D)
    (he : ∀ x (f : UnitTorusL2), ∀ᵐ z ∂(volume : Measure UnitTorus),
      (b.W x f) z = ∫ y, V x (z,y)*f y) :
    Kernel b g where
  ρ z y := e.ρ (z,y)
  u x z y := e.u x (z,y)
  meas_ρ := e.measurable_ρ
  meas_u := hm.div ((Complex.continuous_ofReal.measurable.comp
    (e.measurable_ρ.comp measurable_snd)).mul measurable_const)
  B := max ((g+e.B)/((1+e.L)*g)) (D*(1+e.L)/g)
  nonneg := le_max_of_le_right (by have := e.nonneg; positivity)
  rho_bounded z y := by
    rw [abs_of_pos (e.positive hg _)]
    refine le_max_of_le_left ?_
    have := e.nonneg
    exact div_le_div_of_nonneg_right (by linarith only [e.bounded (z,y)]) (by positivity)
  u_bounded x z y := le_max_of_le_right (e.norm_u hg hd hb x (z,y))
  rows z := e.integral hg (measurable_const.prodMk measurable_id) (e.row z)
  cols y := e.integral hg (measurable_id.prodMk measurable_const) (e.col y)
  kernel x f := by
    filter_upwards [he x f] with z hz
    simp only [hz,e.normalize hg]

def control {d : Modes.Sample Ω} {S : ℝ} (b : Source Q d S)
    (hm : Measurable (Function.uncurry V))
    {D : ℝ} (hd : 0 ≤ D) (hb : ∀ x z, ‖V x z‖ ≤ D)
    (he : ∀ x (f : UnitTorusL2), ∀ᵐ z ∂(volume : Measure UnitTorus),
      (b.W x f) z = ∫ y, V x (z,y)*f y) :
    (e.build hg b hm hd hb he).Rows K where
  C := e.C
  D := (1+e.L)^58
  nonneg := e.constant
  bound x z := by
    change (∫ y, ‖(e.ρ (z,y):ℂ)*(g:ℂ)*e.u x (z,y)‖) ≤ e.C
    simp only [e.normalize hg]
    exact e.bound x z
  moments z y := e.normalized_moment hg (z,y)
  cost := e.cost

end Envelope
end Critical.Stay.Source
