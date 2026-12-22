import Critical.TangentFlowWarmGaussian


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowWarmProductFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
set_option synthInstance.maxSize 1024
open ProbabilityTheory
open scoped NNReal
local notation "χ" => compactTorusCharacter 1

local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
variable {s : ℝ} {Q : Measure UnitTorus}
local notation "Z" => UnitTorus × Ends × Ends

private theorem fourth_two {a b d : ℝ} (hd : 0 ≤ d) (he : d ≤ a+b) :
    d^4 ≤ 8*(a^4+b^4) := by
  have hb : d^2 ≤ 2*(a^2+b^2) := (pow_le_pow_left₀ hd he 2).trans
    (by nlinarith only [sq_nonneg (a-b)])
  nlinarith only [sq_nonneg (a^2-b^2),pow_le_pow_left₀ (sq_nonneg d) hb 2]

private theorem weight_sum (hs : 0 < s) (x y : UnitTorus) :
    charWeight s (x+y) ≤ 16/s*(charWeight s x * charWeight s y) := by
  have hi : dist (x+y) 0 ≤ dist x 0 + dist y 0 := by
    simpa only [dist_zero_right] using norm_add_le x y
  have hh : dist (x+y) 0 ^ 2 ≤ 2*(dist x 0 ^ 2+dist y 0 ^ 2) :=
    (pow_le_pow_left₀ dist_nonneg hi 2).trans
      (by nlinarith only [sq_nonneg (dist x 0 - dist y 0)])
  have he := div_le_div_of_nonneg_right (fourth_two dist_nonneg hi) hs.le
  have hx := (char_weight hs x).1
  have hy := (char_weight hs y).1
  refine le_trans (b:=8*(charWeight s x+charWeight s y)) ?_ ?_
  · unfold charWeight
    rw [mul_div_assoc,add_div] at he
    linarith only [hs,he,hh,sq_nonneg (dist x 0),sq_nonneg (dist y 0)]
  rw [div_mul_eq_mul_div,le_div_iff₀ hs]
  nlinarith only [mul_le_mul_of_nonneg_left hx (hs.le.trans hy),
    mul_le_mul_of_nonneg_left hy (hs.le.trans hx)]

def meanWeight (s : ℝ) (f : Ends → ℂ) :=
  ∫ z, charWeight s (z.1-z.2)*‖f z‖ ∂ν

def offset (p : Z) := p.1 + ((p.2.1.1-p.2.1.2)+(p.2.2.1-p.2.2.2))

def charge (s : ℝ) (f g : Ends → ℂ) (p : Z) :=
  ((4*s*Real.exp (-s):ℝ):ℂ) * (f p.2.1 * g p.2.2)

private theorem charge_point (hs : 0 < s) (f g : Ends → ℂ) (p : Z) :
    charWeight s (offset p)*‖charge s f g p‖ ≤
      (1024/s)*(charWeight s p.1 *
        ((charWeight s (p.2.1.1-p.2.1.2)*‖f p.2.1‖) *
         (charWeight s (p.2.2.1-p.2.2.2)*‖g p.2.2‖))) := by
  let x := p.2.1.1-p.2.1.2
  let y := p.2.2.1-p.2.2.2
  have hw := (weight_sum hs p.1 (x+y)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (weight_sum hs x y) (hs.le.trans (char_weight hs p.1).1)) (by positivity))
  have hv := (hs.trans_le (char_weight hs p.1).1).le
  have hx := (hs.trans_le (char_weight hs x).1).le
  have hy := (hs.trans_le (char_weight hs y).1).le
  rw [charge,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),norm_mul]
  have hc : 4*s*Real.exp (-s) ≤ 4*s :=
    mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.le))
  refine (mul_le_mul hw (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
    (by positivity)).trans_eq ?_
  unfold x y
  field_simp
  ring

theorem charge_weight [IsProbabilityMeasure Q] (hs : 0 < s)
    {f g : Ends → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hq : (∫ z, charWeight s z ∂Q) ≤ 2000000*s) :
    (∫ p, charWeight s (offset p)*‖charge s f g p‖ ∂Q.prod ((ν).prod (ν))) ≤
      2048000000*(meanWeight s f * meanWeight s g) := by
  let F (z : Ends) := charWeight s (z.1-z.2)*‖f z‖
  let G (z : Ends) := charWeight s (z.1-z.2)*‖g z‖
  have hp (f : Ends → ℂ) : 0 ≤ meanWeight s f :=
    integral_nonneg (fun z => mul_nonneg (hs.le.trans (char_weight hs _).1) (norm_nonneg _))
  have hu : Continuous (fun p : Z => charWeight s (offset p)*‖charge s f g p‖) := by
    unfold offset charWeight charge;fun_prop
  have hv : Continuous (fun p : Z => (1024/s)*(charWeight s p.1*(F p.2.1*G p.2.2))) := by
    unfold F G charWeight;fun_prop
  refine (integral_mono
    (hu.integrable_of_hasCompactSupport (μ:=Q.prod ((ν).prod (ν))) (HasCompactSupport.of_compactSpace _))
    (hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (charge_point hs f g)).trans ?_
  rw [integral_const_mul,integral_prod_mul (charWeight s) (fun u : Ends × Ends => F u.1*G u.2),
    integral_prod_mul F G]
  change 1024/s*((∫ z, charWeight s z ∂Q)*(meanWeight s f * meanWeight s g)) ≤ _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq
    (mul_nonneg (hp f) (hp g))) (by positivity : 0 ≤ 1024/s)).trans_eq ?_
  field_simp
  ring

end Warm

end Critical.Tangent.Cubic
