import FixedMass.ScreeningCorrectionKernel
import PaperAlignment.CommonPowerPrefix

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonPowerSymbolTorusUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open Alarm.OffBall.Source Alarm.OffBall.Source.Arc
open Alarm.Mass.Force
variable {Ξ : Type} [MeasurableSpace Ξ]

open Stay.Source.EndpointKernel Cluster

local notation "Quad" => (UnitTorus × UnitTorus) × (UnitTorus × UnitTorus)
variable {L c w : ℝ} {K₀ : Tape j → Pair → ℂ}

open ProbabilityTheory

open Topology
variable {hσ : 0 < σ} {hu : σ ≤ 1} 

local instance commonPowerSymbolTorusProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {μ : Measure Ξ} [IsProbabilityMeasure μ] {F H : Ξ → Pair → ℂ}
local notation "ν₄" => (Measure.prod ρ ρ)



variable {G H : KineticMatrix} {ε : ℝ}
private theorem power_symbol {x y : ℝ} (ht : 0 < t) (hx : 0 < x) (hy : 0 < y)
    (he : 0 ≤ ε) (hh : (1-8*ε)*y ≤ x) :
    correctionSymbol t x - correctionSymbol t y ≤ 128*ε/t := by
  by_cases hu : 1/16 ≤ ε
  · have hh := correctionSymbol_pos ht hy
    refine (sub_le_self _ hh.le).trans ((correctionSymbol_le_inv_time ht hx).trans ?_)
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by linarith only [hu]) ht.le
  let c := 1-8*ε
  have hc : 1/2 ≤ c := by unfold c; linarith only [hu]
  have hc' : c ≤ 1 := by unfold c; linarith only [he]
  have h₀ : 0 < c := lt_of_lt_of_le (by norm_num) hc
  have h₁ := mul_le_of_le_one_right ht.le hc'
  have hs := mul_pos ht h₀
  refine (sub_le_sub (Screen.corr_rescale ht hy h₀ hc' hh) le_rfl).trans ?_
  have h := correctionSymbol_norm_sub_le hy hs le_rfl h₁
  rw [Real.norm_eq_abs, Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr h₁)] at h
  refine ((le_abs_self _).trans h).trans ?_
  rw [show -(t*c-t)=t*(8*ε) by unfold c; ring]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num)
    (by positivity) (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hc ht.le) 2)) (by positivity)).trans_eq ?_
  field_simp
  ring


theorem power_lipschitz (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
    (ht : 0 < t) (he : 0 ≤ ε) (hd : ∀ i j, |G i j - H i j| ≤ ε) (k : Grid 4) :
    |correctionSymbol t (matrixSymbol G k) - correctionSymbol t (matrixSymbol H k)| ≤
      128*ε/t := by
  let a := matrixHeat G hG
  let b := matrixHeat H hH
  have hl (G : KineticMatrix) (hG : matrixCube G (1/8)) : frequency k ≤ 2*matrixSymbol G k := by
    have hh := (abs_le.mp (hG.bound (by norm_num) k)).1
    rw [show massiveFrequency 1 k = 1+frequency k from rfl] at hh
    linarith only [hh]
  have h := abs_le.mp (matrixSymbol_change he hd k)
  refine abs_sub_le_iff.mpr ⟨power_symbol ht (a.pos k) (b.pos k) he ?_,
    power_symbol ht (b.pos k) (a.pos k) he ?_⟩
  · change (1-8*ε)*matrixSymbol H k ≤ matrixSymbol G k
    linarith only [h.1,mul_le_mul_of_nonneg_left (hl H hH) he]
  · change (1-8*ε)*matrixSymbol G k ≤ matrixSymbol H k
    linarith only [h.2,mul_le_mul_of_nonneg_left (hl G hG) he]

theorem half_exp (ht : 0 < t) (a : HeatSymbol) (k : Grid 4) :
    correctionSymbol t (a.ω k) ≤ (2/t)*Real.exp (-t*(frequency k/4)) := by
  refine (correctionSymbol_le_halfHeat ht (a.pos k)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hl : 1+frequency k ≤ 2*a.ω k := a.lower k
  unfold freeHeatSymbol
  rw [Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hl ht.le,ht]

theorem power_decay (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
    (ht : 0 < t) (he : 0 ≤ ε) (hd : ∀ i j, |G i j - H i j| ≤ ε) (k : Grid 4) :
    |correctionSymbol t (matrixSymbol G k) - correctionSymbol t (matrixSymbol H k)| ≤
      32*Real.sqrt ε/t * Real.exp (-(t/16)*frequency k) := by
  let a := matrixHeat G hG
  let b := matrixHeat H hH
  let d := |correctionSymbol t (a.ω k) - correctionSymbol t (b.ω k)|
  have h₀ : d ≤ 128*ε/t := power_lipschitz hG hH ht he hd k
  have h₁ : d ≤ 4/t * Real.exp (-t*(frequency k/4)) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (correctionSymbol_pos ht (a.pos k)),abs_of_pos (correctionSymbol_pos ht (b.pos k))]
    exact (add_le_add (half_exp ht a k) (half_exp ht b k)).trans_eq (by ring)
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq,mul_pow,div_pow,mul_pow,Real.sq_sqrt he,sq (Real.exp _),←Real.exp_add]
  refine (mul_le_mul h₀ h₁ (abs_nonneg _) (by positivity)).trans ?_
  have hf : 0 ≤ frequency k := frequency_nn k
  have hh : Real.exp (-t*(frequency k/4)) ≤
      Real.exp (-(t/16)*frequency k + -(t/16)*frequency k) := by
    exact Real.exp_le_exp.mpr (by linarith only [mul_nonneg ht.le hf])
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by positivity))
    (by positivity : 0 ≤ 128*ε/t)).trans ?_
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [div_mul_div_comm,←sq]
  exact div_le_div_of_nonneg_right (by linarith only [he]) (sq_nonneg _)

end Comparison
end Critical.Shield.Reset
