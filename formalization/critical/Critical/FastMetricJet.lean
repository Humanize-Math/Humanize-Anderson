import Critical.FastScreenLine

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

open Trajectory.Body
local instance fastMetricOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "I" => Grid 4
variable {a L : Coordinates.Kinetic} {s t : ℝ}

def slopeAt (t : ℝ) (a L : Coordinates.Kinetic) (k : I) :=
  corrSlope t (refSymbol a k) (metricSymbol L k)

def screenJet (t : ℝ) (a L : Coordinates.Kinetic) := harmonics (slopeAt t a L)

theorem symbol_add (a L : Coordinates.Kinetic) (s : ℝ) (k : I) :
    refSymbol (a+s • L) k = refSymbol a k + s*metricSymbol L k := by
  simp only [refSymbol,Modes.matrixSymbol,Modes.matrixForm,G,Matrix.of_apply,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,metricSymbol,add_assoc,Finset.mul_sum,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem symbol_cost (L : Coordinates.Kinetic) (k : I) :
    |metricSymbol L k| ≤ 4*‖L‖*frequency k := by
  have hh := (cube (0,0,L) (show ‖kinetic (0,0,L)‖ ≤ ‖L‖ from le_rfl)).bound (norm_nonneg L) k
  change |refSymbol L k - massiveFrequency 1 k| ≤ _ at hh
  have ht := symbol_add 0 L 1 k
  rw [zero_add,one_smul,one_mul,show refSymbol 0 k = massiveFrequency 1 k by
      rw [refSymbol,show G (0,0,0) = 1 by ext; simp [G],Modes.matrixSymbol_one]] at ht
  rwa [ht,add_sub_cancel_left] at hh

theorem slopeAt_bound (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (L : Coordinates.Kinetic) (k : I) :
    |slopeAt t a L k| ≤ 8*‖L‖*cap t k := by
  have hx := refSymbol_pos ha k
  have hh : |metricSymbol L k| ≤ 8*‖L‖*refSymbol a k := by
    refine (symbol_cost L k).trans ?_
    have he := refSymbol_low ha k
    rw [show massiveFrequency 1 k = 1+frequency k from rfl] at he
    linarith only [mul_le_mul_of_nonneg_left he (norm_nonneg L),norm_nonneg L]
  have hp := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ht hx))
  have hl := (corrSlope_le ht hx (abs_of_pos hx).le).trans (corrCost ht hx (refSymbol_low ha k))
  change |corrSlope t (refSymbol a k) (refSymbol a k)| ≤ cap t k at hl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 8*‖L‖))
  rw [slopeAt,corrSlope,corrSlope,abs_div,abs_div,abs_mul,abs_mul,
    abs_of_pos hx,abs_of_pos hp,← mul_div_assoc,← mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh (abs_nonneg _)) hp.le

theorem slopeAt_sum (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (L : Coordinates.Kinetic) :
    Summable (slopeAt t a L) :=
  Summable.of_norm_bounded _ ((cap_sum ht).mul_left (8*‖L‖)) fun k =>
    (Real.norm_eq_abs _).trans_le (slopeAt_bound ht ha L k)

theorem jet_symm (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (L : Coordinates.Kinetic) :
    Symmetric (screenJet t a L) := harmonics_symm (slopeAt_sum ht ha L)

theorem jet_const (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (L : Coordinates.Kinetic) :
    screenJet t a L (torusOperatorMode 1 0) = 0 := by
  rw [screenJet,harmonics_mode (slopeAt_sum ht ha L)]
  simp [slopeAt,corrSlope,symbol_zero]

theorem screen_jet (ht : 0 < t) (ha : ‖a‖ < 1/8) (L : Coordinates.Kinetic) :
    HasDerivAt (fun s : ℝ => screen t (a+s • L)) (screenJet t a L) 0 := by
  have hc : Continuous (fun s : ℝ => a+s • L) := by fun_prop
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp
    (hc.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (show a+(0:ℝ) • L ∈
      Metric.ball (0:Coordinates.Kinetic) (1/8) by simpa using ha)))
  have hb (s : ℝ) (hs : s ∈ Metric.ball (0:ℝ) ε) : ‖a+s • L‖ ≤ 1/8 := by
    have hh := Metric.mem_ball.mp (h hs)
    rw [dist_zero_right] at hh
    exact hh.le
  have h₀ : (0:ℝ) ∈ Metric.ball 0 ε := Metric.mem_ball_self hε
  have hh := hasDerivAt_tsum_of_isPreconnected
    (g := fun k s => refShift t (a+s • L) k • tone k)
    (g' := fun k s => slopeAt t (a+s • L) L k • tone k)
    ((cap_sum ht).mul_left (8*‖L‖)) Metric.isOpen_ball
    (convex_ball (0:ℝ) ε).isPreconnected
    (fun k s hs => (corrSlope_deriv (f := fun u => refSymbol (a+u • L) k)
      ht (refSymbol_pos (hb s hs) k) (by
        simp_rw [symbol_add]
        simpa only [one_mul] using (((hasDerivAt_id' s).mul_const (metricSymbol L k)).const_add
          (refSymbol a k)))).smul_const (tone k))
    (fun k s hs => (norm_smul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (tone_norm k)).trans
        ((Real.norm_eq_abs _).trans_le (slopeAt_bound ht (hb s hs) L k))))
    h₀ (harmonics_sum (shift_sum ht (hb 0 h₀))) h₀
  simpa only [screen,screenJet,harmonics,zero_smul,add_zero] using hh

end Critical.LinearFlow.Meter

