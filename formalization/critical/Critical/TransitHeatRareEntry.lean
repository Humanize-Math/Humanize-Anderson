import Critical.TransitHeatRareField
import Critical.TransitPointJet

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatRareEntryInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

def RareFields (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (X : ℝ) : Prop :=
  ∀ {a : ℝ}, 0 < a → ∀ {R : ℝ}, 0 < R → R ≤ 1 → ∀ {u v : RollingNoise.Range a},
    RollingNoise.Box.Fits R u → RollingNoise.Box.Fits R v →
    ∀ {μ : Measure (ℕ → Ω)}, μ ≤ ν₀ →
    ∀ {t : ℝ}, 1 ≤ t → μ univ ≤ ENNReal.ofReal (Real.exp (-2*t)) →
    (∫ ω, ‖φ.sample (Seed.copy W 0) u ω - φ.sample (Seed.copy W 0) v ω‖^2 ∂μ) ≤
      X*R⁻¹^12 * dist u v ^ 2 * Real.exp (-t)

theorem rare_fields (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) : ∀ᶠ A in atTop, RareFields W φ (Real.exp (2*A)) := by
  obtain ⟨K,_,h⟩ := RollingNoise.Box.field_rare φ (Seed.copy W 0)
  filter_upwards [(Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))).eventually
    (eventually_ge_atTop K)] with A hA
  intro a ha R hr hr' u v h₀ h₀' μ hμ t ht hm
  exact (h ha hr hr' h₀ h₀' hμ ht hm).2.trans (by
    change K ≤ Real.exp (2*A) at hA
    gcongr)

variable {X R t : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ] {u : Input}
    (p : s.Account X) (h : s.Room w) (g : s.Room u)

include p

theorem charge_rare (hF : RareFields W φ X) (hμ : μ ≤ ν₀)
    (ht : 1 ≤ t) (hm : μ univ ≤ ENNReal.ofReal (Real.exp (-2*t)))
    (hr : 0 < R) (hr' : R ≤ 1)
    (hu : RollingNoise.Box.Fits R h.indexScale) (hv : RollingNoise.Box.Fits R g.indexScale) :
    Integrable (fun z => charge X h g z ^ 2) μ ∧
      (∫ z, charge X h g z ^ 2 ∂μ) ≤ X^14 * dist w u ^ 2 * Real.exp (-t) := by
  have hX := p.pos
  have hh : R⁻¹ ≤ X := by
    have hr₀ := h.indexScale.property.1.trans hu.upper
    have hh := one_div_le_one_div_of_le (Real.exp_pos _) hr₀
    rw [one_div,one_div] at hh
    rw [← Real.exp_neg,neg_neg] at hh
    exact hh.trans p.exp_bound
  let F (z : ℕ → Ω) := ‖φ.sample (Seed.copy W 0) h.data.i.ε z -
    φ.sample (Seed.copy W 0) g.data.i.ε z‖
  have hi : Integrable (fun z => F z ^ 2) μ :=
    (p.field (Real.exp_pos _) hr hr' hu hv).1.mono_measure hμ
  have hx : (∫ z, F z ^ 2 ∂μ) ≤ X^13 * dist w u ^ 2 * Real.exp (-t) := by
    refine (hF (Real.exp_pos _) hr hr' hu hv hμ ht hm).trans ?_
    have h₀ : X*R⁻¹^12 ≤ X^13 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 12) hX.le).trans_eq
        (by ring)
    exact mul_le_mul_of_nonneg_right (mul_le_mul h₀
      (pow_le_pow_left₀ dist_nonneg (h.scale_dist g) 2) (sq_nonneg _) (by positivity))
      (Real.exp_pos _).le
  have he (z) : charge X h g z ^ 2 ≤ 2*X^10 * dist w u ^ 2 + 128 * F z ^ 2 := by
    change (X^5*dist w u+8*F z)^2 ≤ _
    nlinarith only [sq_nonneg (X^5 * dist w u - 8 * F z)]
  have h₁ := (integrable_const (μ := μ) (2*X^10 * dist w u ^ 2)).add (hi.const_mul 128)
  have hy := (charge_second p h g hr hr' hu hv).1.mono_measure hμ
  refine ⟨hy,(integral_mono hy h₁ he).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const (2*X^10 * dist w u ^ 2)) (hi.const_mul 128),
    integral_const,smul_eq_mul,integral_const_mul]
  have hu' : μ.real univ ≤ Real.exp (-t) := by
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans ?_
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by linarith only [ht])
  have h₃ : 2*X^10 + 128*X^13 ≤ X^14 := by
    rw [pow_succ X 13]
    linarith only [mul_le_mul_of_nonneg_left p.large (by positivity : 0 ≤ X^13),
      pow_le_pow_right₀ p.one (by decide : 10 ≤ 13),show 0 ≤ X^13 by positivity]
  exact (add_le_add (mul_le_mul_of_nonneg_right hu' (by positivity : 0 ≤ 2*X^10*dist w u^2))
    (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 128))).trans (by
      linarith only [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h₃ (sq_nonneg (dist w u))) (Real.exp_pos (-t)).le])


end Gauge
end Critical.Shield.Method.Vary
