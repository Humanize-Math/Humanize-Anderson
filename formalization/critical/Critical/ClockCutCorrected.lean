import Critical.ClockCutPulse
import Critical.ShortCubicNatural

/-! The measured packet minus its instantaneous tree and the corresponding derivative. -/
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





namespace FourPoint
open Quadrature


variable {G : KineticMatrix}


open Shield.Alarm.Mass.Force.Mean PairPath

open Triple Twist
variable {z : Record.Box} {t : ℝ}








def error (μ : Measure Z) (V : Z → UnitTorusOperator) (G : KineticMatrix) (x : ℝ)
    (k l : Grid 4) :=
  packet μ V k l - radiusTime x ^ 2 * (Tree.scalar μ V).re ^ 3 * oriented G (radiusTime x) k l

def expense (μ : Measure Z) (V : Z → UnitTorusOperator) (z : Record.Box) (x B : ℝ) :=
  12*fee μ V z x + 648*radiusTime x^2 * PairHeat.charge μ V ^ 2 * B

variable {U W : ℝ → Z → UnitTorusOperator} {l u : ℝ}

theorem continuous_error (μ : Measure Z) [IsProbabilityMeasure μ] (h : Windowed U)
    (G : KineticMatrix) (k m : Grid 4) :
    Continuous (fun t => error μ (U t) G t k m) := by
  have hc : Continuous (fun t => packet μ (U t) k m) :=
    (Complex.continuous_re.comp (continuous_four μ h (0,m) (m,0) (k,0) (0,k))).add
      (continuous_const.mul
        (Complex.continuous_re.comp (continuous_four μ h (k,m) (m,0) (0,k) (0,0))))
  have he : Continuous (fun t => radiusTime t ^ 2 * oriented G (radiusTime t) k m) :=
    continuous_iff_continuousAt.mpr fun t => (oriented_deriv G t k m).continuousAt
  simp only [error,mul_right_comm _ ((Tree.scalar μ _).re^3)]
  exact hc.sub (he.mul ((Complex.continuous_re.comp (Tree.scalar_cont μ h)).pow 3))

theorem error_eq (hi : Inputs V D a x) (hx : x ≤ 0) (μ : Measure Z)
    [IsProbabilityMeasure μ] (G : KineticMatrix) (k m : Grid 4) :
    error μ V G x k m = packet μ V k m -
      radiusTime x ^ 2 * PairHeat.charge μ V ^ 3 * oriented G (radiusTime x) k m := by
  rw [error,Tree.scalar_eq μ hi hx,Complex.ofReal_re]

theorem pulse_deriv (μ : Measure Z) [IsProbabilityMeasure μ] (h : Force.Segment U W l u)
    (ht : x ∈ Ioo l u) (k m : Grid 4) :
    HasDerivAt (fun t => packet μ (U t) k m) (pulse μ (U x) (W x) k m) x :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (derive μ h ht (0,m) (m,0) (k,0) (0,k))).add
    ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      (derive μ h ht (k,m) (m,0) (0,k) (0,0))).const_mul 2)

theorem derivative_cost {d B : ℝ} (h : Force.Segment U W l u)
    (ht : x ∈ Ioo l u) (hi : Inputs (U x) (W x) (HeatVectors.a z) x)
    (hs : Stationary μ (U x) x) (hr : Preserves (U x))
    (hR : Rule z.matrix (radiusTime x) d) (hg : 1/2 ≤ Real.sqrt z.matrix.det) (hx : x ≤ 0)
    (hb : PairPath.rawCost (n:=2) x (relativeSource μ (U x) (W x) x coarseCovarianceOrder) ≤ B)
    (k m : Grid 4) : ∃ v, HasDerivAt (fun t => error μ (U t) z.matrix t k m) v x ∧
      gate z.matrix x k m * |v| ≤ expense μ (U x) z x B := by
  have hd := velocity_real hi z.cube rfl hr
  have hb' := (Complex.abs_re_le_norm _).trans ((Tree.scalarDot_bound h ht hx hi hr hd hs).trans hb)
  have he : HasDerivAt (fun t => (Tree.scalar μ (U t)).re)
      (Tree.scalarDot μ (U x) (W x)).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (Tree.scalar_deriv μ h ht)
  refine ⟨_,(pulse_deriv μ h ht k m).sub (chart_deriv z.matrix x k m he),?_⟩
  rw [Tree.scalar_eq μ hi hx,Complex.ofReal_re,← sub_sub]
  have hw := (gate_pos z.matrix x k m).le
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hw).trans ?_
  rw [mul_add]
  refine add_le_add (pulse_cost hi hs rfl hR hg hx k m) ?_
  apply (mul_le_of_le_one_left (abs_nonneg _) (gate_le hR.wide x k m)).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ 3 * radiusTime x ^ 2 * PairHeat.charge μ (U x)^2 by positivity)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hb' (by positivity)) (oriented_bound hR k m)
    (abs_nonneg _) (by have := (abs_nonneg _).trans hb'; positivity)).trans_eq (by ring)

end FourPoint
end Critical.TwoLoop.Physical.Character

