import Critical.TransitArcScalarPayments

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


open Ordered (tiers grow)
theorem tier_numerics (hn : Wide N) (hs : 0 ≤ σ) (hr : r ≤ t) :
    let g := 1/Real.sqrt N
    let T := duoScale N σ
    let D := grow ((H)^3*g^4) ((H)*g^3) r t
    let E := grow ((H)^3*(T*g^3)) ((H)*T*g^2) r t
    D ≤ cornerCost N r t 96 ∧ D ≤ 1/(H)^148 ∧ E ≤ σ*cornerCost N r t 36 := by
  intro g T D E
  have hp := zero_lt_one.trans_le hn.1
  have hh : 0 < H := by linarith only [hn.2.1]
  have hw : g = 1/(H)^50 := by
    unfold g Origin.root
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hp.le]
    norm_num
  have hv : T = (H)^10*σ := rfl
  have he : Real.exp (r-t) ≤ 1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr hr)
  have he₀ := (Real.exp_pos (r-t)).le
  have hh₀ : D = 4*(1/(H)^197+1/(H)^149*Real.exp (r-t)) := by
    unfold D grow
    rw [hw]
    field_simp
    ring
  have hh₁ : E = σ*(4*(1/(H)^137+1/(H)^89*Real.exp (r-t))) := by
    unfold E grow
    rw [hw,hv]
    field_simp
    ring
  have h₀ (i j k : ℕ) (h₁ : i+1+100 ≤ j) (h₂ : i+1 ≤ k) :
      4*(1/(H)^j+1/(H)^k*Real.exp (r-t)) ≤ cornerCost N r t i := by
    refine le_trans ?_ (corner_absorb hn (le_refl (i+1))
      (show 4 ≤ H by linarith only [hn.2.1]))
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hz : 1/(H)^(i+1)*(1/N) = 1/(H)^(i+1+100) := by
      rw [pow_add (H) (i+1) 100,hundred hp,one_div_mul_one_div]
    rw [cornerCost,mul_add,hz]
    exact add_le_add (cheaper hn h₁) (mul_le_mul_of_nonneg_right (cheaper hn h₂) he₀)
  rw [hh₀,hh₁]
  refine ⟨h₀ _ _ _ (by decide) (by decide),?_,
    mul_le_mul_of_nonneg_left (h₀ _ _ _ (by decide) (by decide)) hs⟩
  have hd : 1/(H)^149*Real.exp (r-t) ≤ 1/(H)^149 :=
    mul_le_of_le_one_right (by positivity) he
  have hm := mul_le_mul_of_nonneg_right (show 8 ≤ H by linarith only [hn.2.1])
    (show 0 ≤ 1/(H)^149 by positivity)
  have hu : (H)*(1/(H)^149) = 1/(H)^148 := by field_simp;ring
  linarith only [hd,hm,hu,cheaper hn (by decide : 149 ≤ 197)]

end Critical.Tangent.Cubic.Feed.Scalar
