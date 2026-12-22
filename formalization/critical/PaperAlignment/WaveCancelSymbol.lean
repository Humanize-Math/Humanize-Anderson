import PaperAlignment.CommonPowerLink
import PaperAlignment.CommonRecenterFactor

/-! A Lipschitz bound in the measuring matrix retaining a quarter
heat multiplier. All constants are uniform on the full kinetic cube. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact MatrixSmoothing
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveCancelSymbolFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
local instance waveCancelSymbolTorus : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β N K B L : ℝ} {q : Plan β} {m : Method q.setup}
  {y : Contact (Space Ω) β} (p v : Reference y) {G₀ : KineticMatrix}
  {w d C D t : ℝ}

local notation "e₀" => torusOperatorMode 1 (0 : Grid 4)
local notation "K₀" => y.a.shortGreen y.s
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus


private theorem cancel_symbol_one {x z b : ℝ} (ht : 0 < t)
    (hx : 0 < x) (hxz : x ≤ z) (hb : b ≤ 2*x) (hd : 0 ≤ d)
    (he : z-x ≤ 4*d*b) :
    |correctionSymbol t x-correctionSymbol t z| ≤ 128*d/t*Real.exp (-(t/4)*b) := by
  have hz := hx.trans_le hxz
  have h₀ (s : ℝ) (hs : 0 < s) : correctionSymbol t s =
      (s+correctionSymbol t s)*Real.exp (-(t*s)) := by
    have hh := Reference.symbol_prod ht hs
    linarith only [hh]
  have h₁ : Real.exp (-(t*x))-Real.exp (-(t*z)) ≤
      t*(z-x)*Real.exp (-(t*x)) := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t*x-t*z))
      (Real.exp_pos (-(t*x))).le
    rw [←Real.exp_add,show t*x-t*z+ -(t*x) = -(t*z) by ring] at h
    linarith only [h]
  have h₂ : x + correctionSymbol t x ≤ (t*x+1)/t := by
    exact (add_le_add le_rfl (correctionSymbol_le_inv_time ht hx)).trans_eq (by field_simp; ring)
  have h₃ : z-x ≤ 8*d*x := he.trans
    ((mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 4*d)).trans_eq (by ring))
  have h₄ : t*x*(t*x+1) ≤ 16*Real.exp (t*x/2) := by
    have hf := Real.add_one_le_exp (t*x/4)
    have hw := mul_le_mul (show t*x ≤ 4*Real.exp (t*x/4) by linarith only [hf])
      (show t*x+1 ≤ 4*Real.exp (t*x/4) by linarith only [hf]) (by positivity) (by positivity)
    rw [show 4*Real.exp (t*x/4)*(4*Real.exp (t*x/4)) =
      16*(Real.exp (t*x/4)*Real.exp (t*x/4)) by ring,← Real.exp_add,
      show t*x/4+t*x/4 = t*x/2 by ring] at hw
    exact hw
  rw [abs_of_nonneg (sub_nonneg.mpr (Screen.corr_antitone ht hx hxz))]
  have hh := correctionSymbol_pos ht hx
  calc
    _ ≤ (x+correctionSymbol t x)*(Real.exp (-(t*x))-Real.exp (-(t*z))) := by
      have h := mul_le_mul_of_nonneg_right (Reference.symbol_mono ht hx hxz)
        (Real.exp_pos (-(t*z))).le
      linarith only [h,h₀ x hx,h₀ z hz]
    _ ≤ (t*x+1)/t * (t*(8*d*x)*Real.exp (-(t*x))) :=
      mul_le_mul h₂ (h₁.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h₃ ht.le) (Real.exp_pos _).le))
        (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hxz ht.le))))
        (by positivity)
    _ = 8*d/t * (t*x*(t*x+1)) * Real.exp (-(t*x)) := by ring
    _ ≤ 8*d/t * (16*Real.exp (t*x/2)) * Real.exp (-(t*x)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₄ (by positivity)) (by positivity)
    _ = 128*d/t*(Real.exp (t*x/2)*Real.exp (-(t*x))) := by ring
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by linarith only [mul_le_mul_of_nonneg_left hb ht.le])) (by positivity)

theorem cancel_symbol {G H : KineticMatrix}
    (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8)) (ht : 0 < t)
    (hd : 0 ≤ d) (he : ∀ i j, |G i j - H i j| ≤ d) (k : Grid 4) :
    |correctionSymbol t (matrixSymbol G k) - correctionSymbol t (matrixSymbol H k)| ≤
      128*d/t * Real.exp (-(t/4)*frequency k) := by
  have hl (G : KineticMatrix) (hG : matrixCube G (1/8)) : frequency k ≤ 2*matrixSymbol G k := by
    have hh := (abs_le.mp (hG.bound (by norm_num) k)).1
    rw [show massiveFrequency 1 k = 1+frequency k from rfl] at hh
    linarith only [hh]
  have h := abs_le.mp (matrixSymbol_change hd he k)
  rcases le_total (matrixSymbol G k) (matrixSymbol H k) with hh|hh
  · exact cancel_symbol_one ht ((matrixHeat G hG).pos k) hh (hl G hG) hd
      (by linarith only [h.1])
  rw [abs_sub_comm]
  exact cancel_symbol_one ht ((matrixHeat H hH).pos k) hh (hl H hH) hd
    (by linarith only [h.2])

end Critical.Shield.Reset.Comparison
end
