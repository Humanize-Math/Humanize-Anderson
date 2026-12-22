import Critical.MeterEntryCost

/-! Quadratic cost of the initial sample on a scale window with
multiplicative width two. Such windows cover a neighborhood of each
active point. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

variable {X : ℝ} (p : s.Account X) (h : s.Room w) (g : s.Room u)

theorem scale_window (h : s.Room w) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ ∀ᶠ u in 𝓝 w, ∀ g : s.Room u, RollingNoise.Box.Fits R g.indexScale := by
  let R := 3/2*Real.exp w.1
  have he := Real.exp_pos w.1
  have hr : R ≤ 1 := by
    have hh := Real.exp_le_exp.mpr (show w.1 ≤ -1 by linarith only [h.lo])
    rw [Real.exp_neg] at hh
    have hg : (Real.exp 1)⁻¹ ≤ 1/2 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp 1])
    unfold R
    linarith only [hg,hh]
  refine ⟨R,by unfold R; positivity,hr,?_⟩
  have h₀ : Real.exp w.1 ∈ Ioo (R/2) R := by
    unfold R
    constructor <;> linarith only [he]
  filter_upwards [((Real.continuous_exp.comp continuous_fst).tendsto w).eventually
    (isOpen_Ioo.mem_nhds h₀)] with u hu
  intro g
  have he' : (g.indexScale:ℝ) = Real.exp u.1 := by
    change g.data.i.ε = _
    rw [Room.data,record_scale,neg_neg]
  constructor
  · rw [he']; exact hu.1.le
  rw [he']; exact hu.2.le

include p

theorem charge_second (hr : 0 < R) (hr' : R ≤ 1)
    (hu : RollingNoise.Box.Fits R h.indexScale) (hv : RollingNoise.Box.Fits R g.indexScale) :
    Integrable (fun z => charge X h g z ^ 2) ν₀ ∧
      (∫ z, charge X h g z ^ 2 ∂ν₀) ≤ X^14 * dist w u ^ 2 := by
  have hX := p.pos
  have hh : R⁻¹ ≤ X := by
    have hr₀ := h.indexScale.property.1.trans hu.upper
    have hh := one_div_le_one_div_of_le (Real.exp_pos _) hr₀
    rw [one_div,one_div] at hh
    rw [← Real.exp_neg,neg_neg] at hh
    exact hh.trans p.exp_bound
  let F (z : ℕ → Ω) := ‖φ.sample (Seed.copy W 0) h.data.i.ε z -
    φ.sample (Seed.copy W 0) g.data.i.ε z‖
  have hx : Integrable (fun z => F z ^ 2) ν₀ ∧
      (∫ z, F z ^ 2 ∂ν₀) ≤ X^13 * dist w u ^ 2 := by
    obtain ⟨hi,hb⟩ := p.field (Real.exp_pos _) hr hr' hu hv
    refine ⟨hi,hb.trans (mul_le_mul ?_ (pow_le_pow_left₀ dist_nonneg (h.scale_dist g) 2)
      (sq_nonneg _) (by positivity))⟩
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 12) hX.le).trans_eq
      (by ring)
  have he (z) : charge X h g z ^ 2 ≤ 2*X^10 * dist w u ^ 2 + 128 * F z ^ 2 := by
    change (X^5*dist w u+8*F z)^2 ≤ _
    nlinarith only [sq_nonneg (X^5 * dist w u - 8 * F z)]
  have hi := (integrable_const (μ := ν₀) (2*X^10 * dist w u ^ 2)).add (hx.1.const_mul 128)
  have hy : Integrable (fun z => charge X h g z ^ 2) ν₀ := by
    refine hi.mono' ?_ (.of_forall fun z => ?_)
    · have hF : Measurable F :=
        ((φ.measurable_sample (Seed.copy W 0) h.data.i.ε).sub
          (φ.measurable_sample (Seed.copy W 0) g.data.i.ε)).norm
      change AEStronglyMeasurable (fun z => (X^5 * dist w u + 8*F z)^2) ν₀
      exact ((measurable_const.add (measurable_const.mul hF)).pow_const _).aestronglyMeasurable
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact he z
  refine ⟨hy,(integral_mono hy hi he).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const (2*X^10 * dist w u ^ 2)) (hx.1.const_mul 128),
    integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul,integral_const_mul]
  have h₃ : 2*X^10 + 128*X^13 ≤ X^14 := by
    rw [pow_succ X 13]
    linarith only [mul_le_mul_of_nonneg_left p.large (by positivity : 0 ≤ X^13),
      pow_le_pow_right₀ p.one (by decide : 10 ≤ 13),show 0 ≤ X^13 by positivity]
  linarith only [mul_le_mul_of_nonneg_right h₃ (sq_nonneg (dist w u)),hx.2]

end Gauge
end Critical.Shield.Method.Vary
