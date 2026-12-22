import Critical.StayDivision

/-! A spatial upper bound on the 58th moment yields the two Schur
bounds and the normalized moment. The small constant added to the
majorant removes any need for a pointwise lower envelope. -/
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

structure Envelope (Q : ProbabilityMeasure Ω) (V : Ω → UnitTorus × UnitTorus → ℂ) (g K : ℝ) where
  r : UnitTorus × UnitTorus → ℝ
  measurable : Measurable r
  pos : ∀ z, 0 ≤ r z
  B : ℝ
  bounded : ∀ z, r z ≤ B
  L : ℝ
  nonneg : 0 ≤ L
  row : ∀ z, (∫ y, r (z,y)) ≤ L*g
  col : ∀ y, (∫ z, r (z,y)) ≤ L*g
  moment : ∀ z, (∫ x, ‖V x z‖^58 ∂(Q : Measure Ω)) ≤ r z ^ 58
  C : ℝ
  constant : 0 ≤ C
  bound : ∀ x z, (∫ y, ‖V x (z,y)‖) ≤ C
  cost : (2*C^2*g)^2*(1+L)^58 ≤ K/4

namespace Envelope
variable {K : ℝ} (e : Envelope Q V g K) (hg : 0 < g)

def ρ (z : UnitTorus × UnitTorus) := (g + e.r z) / ((1+e.L)*g)
def u (x : Ω) (z : UnitTorus × UnitTorus) := V x z / ((e.ρ z:ℂ)*(g:ℂ))

theorem measurable_ρ : Measurable e.ρ :=
  (measurable_const.add e.measurable).div_const _

include hg

theorem positive (z : UnitTorus × UnitTorus) : 0 < e.ρ z :=
  div_pos (add_pos_of_pos_of_nonneg hg (e.pos z)) (mul_pos (by linarith only [e.nonneg]) hg)

theorem scale (z : UnitTorus × UnitTorus) : (1+e.L)*(e.ρ z*g) = g + e.r z := by
  have ha := e.nonneg
  unfold ρ
  field_simp
  ring

theorem normalize (x : Ω) (z : UnitTorus × UnitTorus) :
    (e.ρ z:ℂ)*(g:ℂ)*e.u x z = V x z :=
  mul_div_cancel₀ _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr (e.positive hg z).ne')
    (Complex.ofReal_ne_zero.mpr hg.ne'))

theorem magnitude (x : Ω) (z : UnitTorus × UnitTorus) :
    ‖e.u x z‖ = ‖V x z‖ / (e.ρ z*g) := by
  rw [u,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (e.positive hg z).le,Real.norm_of_nonneg hg.le]

theorem normalized_moment (z : UnitTorus × UnitTorus) :
    (∫ x, ‖e.u x z‖^58 ∂(Q : Measure Ω)) ≤ (1+e.L)^58 := by
  simp only [e.magnitude hg,div_pow,integral_div]
  rw [div_le_iff₀ (pow_pos (mul_pos (e.positive hg z) hg) _),← mul_pow,e.scale hg]
  exact (e.moment z).trans (pow_le_pow_left₀ (e.pos z) (le_add_of_nonneg_left hg.le) _)

theorem integral {p : UnitTorus → UnitTorus × UnitTorus} (hm : Measurable p)
    (h : (∫ y, e.r (p y)) ≤ e.L*g) :
    (∫ y, |e.ρ (p y)|) ≤ 1 := by
  have hi : Integrable (fun y => e.r (p y)) := by
    refine (integrable_const e.B).mono' (e.measurable.comp hm).aestronglyMeasurable ?_
    exact .of_forall fun y => by rw [Real.norm_of_nonneg (e.pos _)]; exact e.bounded _
  have ha := e.nonneg
  simp only [abs_of_pos (e.positive hg _)]
  simp only [ρ,integral_div,integral_add (integrable_const _) hi,
    integral_const,measureReal_univ_eq_one,one_smul]
  rw [div_le_iff₀ (by positivity)]
  linarith only [h]

end Envelope
end Critical.Stay.Source
