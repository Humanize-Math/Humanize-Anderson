import Critical.TransitArcScalarRotationCost

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 440000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℝ → Channels Ω}
variable {K N σ d e r : ℝ} {x L : Coordinates.Kinetic}
open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos continuum)
open LinearFlow.Meter.Trace
local notation "I" => Grid 4

open Origin
local notation "H" => Origin.root N
variable {b v s : ℝ}

open LinearFlow.Meter (metricSymbol)
open Shield.Alarm.Mass (radius_deriv)
variable {B V₀ : ℝ → ℝ} {β ν : ℝ}


theorem residual_eighth (hn : Wide N) (r t : ℝ) :
    residual N r t/8 ≤ cornerCost N r t 104 := by
  have hp := zero_lt_one.trans_le hn.1
  have he : residual N r t = cornerCost N r t 104 := by
    rw [residual,cornerCost,show (104:ℕ)=100+4 from rfl,pow_add,hundred hp]
  rw [he]
  exact div_le_self (corner_pos hn r t 104).le (by norm_num)

theorem product_cost (hn : Wide N) (hl : ‖L‖ ≤ 1) (hb : |b| ≤ 1/(H)^99)
    (hv : |v| ≤ 1/(H)^25) (r t : ℝ) :
    |8*continuum*b^2| ≤ cornerCost N r t 93 ∧
    |16*continuum*b*v| + |3*trMark L*continuum*b^2| ≤ cornerCost N r t 19 := by
  have hh : 0 < H := by linarith only [hn.2.1]
  have hc : |continuum| ≤ 1 := by
    unfold continuum
    rw [abs_of_pos (by positivity),div_le_iff₀ (by positivity)]
    nlinarith only [Real.two_le_pi]
  have ht : |trMark L| ≤ 4 := (trMark_le L).trans (by linarith only [hl])
  have h₀ : |b| * |b| ≤ cornerCost N r t 94 := by
    refine (mul_le_mul hb hb (abs_nonneg _) (by positivity)).trans ?_
    rw [one_div_mul_one_div,← pow_add]
    exact corner_unit hn (by decide) r t
  have h₁ : |b| * |v| ≤ cornerCost N r t 20 := by
    refine (mul_le_mul hb hv (abs_nonneg _) (by positivity)).trans ?_
    rw [one_div_mul_one_div,← pow_add]
    exact corner_unit hn (by decide) r t
  have h₂ := h₀.trans (corner_le hn (by decide : 20 ≤ 94) r t)
  simp only [sq b,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 8),
    abs_of_pos (by norm_num : (0:ℝ) < 16),abs_of_pos (by norm_num : (0:ℝ) < 3)]
  constructor
  · have h₃ : 8*|continuum| ≤ 8 := by linarith only [hc]
    exact (mul_le_mul h₃ h₀ (by positivity) (by norm_num)).trans
      (corner_absorb hn (by decide) (by linarith only [hn.2.1]))
  rw [mul_assoc (16*|continuum|)]
  have h₃ : 16*|continuum| ≤ 16 := by linarith only [hc]
  have h₄ : 3*|trMark L| * |continuum| ≤ 12 :=
    (mul_le_of_le_one_right (by positivity) hc).trans (by linarith only [ht])
  refine (add_le_add (mul_le_mul h₃ h₁ (by positivity) (by norm_num))
    (mul_le_mul h₄ h₂ (by positivity) (by norm_num))).trans ?_
  rw [← add_mul]
  exact corner_absorb hn (by decide) (by linarith only [hn.2.1])

theorem Products.costs (hn : Wide N) (hl : ‖L‖ ≤ 1)
    (hu : Size μ V N σ) (h : Products μ a V t σ L (residual N r t/8)) :
    |contact μ a V t| ≤ cornerCost N r t 92 ∧
    |contactMark μ a V t σ| ≤ cornerCost N r t 18 := by
  obtain ⟨hb,hv⟩ := product_cost hn hl hu.1 hu.2 r t
  have he := residual_eighth hn r t
  constructor
  · have hz := corner_combine hn (by decide : 92+1 ≤ 104) r t
    have hc := h.1.trans he
    exact abs_le.mpr (by constructor <;> linarith only [hz,(abs_le.mp hb).1,(abs_le.mp hb).2,
      (abs_le.mp hc).1,(abs_le.mp hc).2])
  have hz := corner_combine hn (by decide : 18+1 ≤ 104) r t
  have hc := h.2.trans he
  have h₀ := (abs_sub _ _).trans hv
  rw [add_sub_assoc] at hc
  exact abs_le.mpr (by constructor <;> linarith only [hz,(abs_le.mp h₀).1,(abs_le.mp h₀).2,
    (abs_le.mp hc).1,(abs_le.mp hc).2])

end Critical.Tangent.Cubic.Feed.Scalar
