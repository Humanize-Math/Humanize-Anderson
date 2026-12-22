import Critical.ClockWickMoving
import Critical.HeatProbeBounds

/-! The cutoff field controls the speed of the constant-mode variance by the third tensor. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 350000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}




open Quadrature

variable {H : ℝ}

theorem third_damped (h : Inputs V D a x) (hs : Stationary μ V x)
    (ht : Bounds (tensor (I:=Fin 3) μ V x) x H) (k : Grid 4) :
    Stable.damp 1 k x * |Mass.component μ V k| ≤ radiusTime x*H := by
  obtain ⟨b,K,J,hb,hK,hJ,hy,hc,he⟩ := ht.rate
  have hd (z : Ends (Fin 3)) : Stable.damp 1 k x * ‖test x (triple k) z‖ ≤ 1 := by
    rw [triple_read,read_norm]
    exact read_bound (by intro i j; simp) k x
  have hu := price_triple (F := test x (triple k)) (by positivity) hK
    (show 0 ≤ Stable.damp 1 k x from (Real.exp_pos _).le) (Bounds.weaken hy hb hK) hd hc
  rw [mul_comm K,triple_mass h hs,Complex.norm_real,Real.norm_eq_abs] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (fee_lo hJ) hK).trans he) (Mass.pos _).le)

def rootTerm (x : ℝ) (k : Grid 4) :=
  Real.exp (-(radiusTime x/2*matrixSymbol Record.Box.origin.matrix k/2))

theorem connector_price (a : RealAxis.HeatSymbol) (x : ℝ) (k : Grid 4) :
    multiplier a x k ≤ 2*radiusTime x*(rootTerm x k*Stable.damp 1 k x) := by
  have he : Record.Box.origin.matrix = 1 := by
    ext i j
    simp [Record.Box.matrix,Record.Box.origin]
  rw [Mass.multiplier,rootTerm,Stable.damp,← Real.exp_add,he]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_pos zero_lt_two (Mass.pos x)).le
  have hh : 1+squareSum (periodicFrequency 1 k) ≤ 2*a.ω k := a.lower k
  rw [matrixSymbol,arg,matrixForm_one]
  linarith only [mul_le_mul_of_nonneg_left hh (Mass.pos x).le,Mass.pos x]

theorem flux_price :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol}
      {x H : ℝ}, 0 ≤ H → Inputs V D a x → Stationary μ V x →
      Bounds (tensor (I:=Fin 3) μ V x) x H → |Mass.triple μ V a x| ≤ C*H := by
  obtain ⟨C,hC,h⟩ := ShortTest.heat_trace
  refine ⟨8*C,by positivity,?_⟩
  intro V D a x H hH hi hs ht
  obtain ⟨B,hB⟩ := hi.field.bound
  have hh := triple_sum μ a x hi.field.meas (abs_nonneg B) (fun z => (hB z).trans (le_abs_self B))
  refine le_of_tendsto (hh.abs) (.of_forall fun s => ?_)
  have hp := Mass.pos x
  have he (k : Grid 4) :
      |multiplier a x k * component μ V k| ≤ 2*radiusTime x*(radiusTime x*H)*rootTerm x k := by
    rw [abs_mul,abs_of_pos (multiplier_pos a x k)]
    calc
      _ ≤ 2*radiusTime x*(rootTerm x k*Stable.damp 1 k x) * |Mass.component μ V k| :=
        mul_le_mul_of_nonneg_right (connector_price a x k) (abs_nonneg _)
      _ = 2*radiusTime x*(Stable.damp 1 k x*|Mass.component μ V k|)*rootTerm x k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (third_damped hi hs ht k) (by positivity)) (Real.exp_pos _).le
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun k _ => he k)).trans ?_)
  rw [← Finset.mul_sum]
  have hu : (radiusTime x/2)^2 * (∑ k ∈ s, rootTerm x k) ≤ C := h (half_pos hp) Record.Box.origin s
  linarith only [mul_le_mul_of_nonneg_right hu hH]

end Critical.TwoLoop.Physical.Character
