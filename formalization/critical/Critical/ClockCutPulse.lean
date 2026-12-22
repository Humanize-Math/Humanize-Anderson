import Critical.ClockCutChange

/-! The two matched routings of the measured four-frequency packet. -/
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







def gate (G : KineticMatrix) (x : ℝ) (k l : Grid 4) :=
  gauss G (radiusTime x) (1/2) l * gauss G (radiusTime x) (1/2) k

def pulse (μ : Measure Z) (V D : Z → UnitTorusOperator) (k l : Grid 4) :=
  (change μ V D (0,l) (l,0) (k,0) (0,k)).re + 2*(change μ V D (k,l) (l,0) (0,k) (0,0)).re

theorem gate_pos (G : KineticMatrix) (x : ℝ) (k l : Grid 4) :
    0 < gate G x k l := mul_pos (Real.exp_pos _) (Real.exp_pos _)

theorem gate_le (hG : matrixCube G (1/8)) (x : ℝ) (k l : Grid 4) :
    gate G x k l ≤ 1 :=
  mul_le_one₀ (half_le hG (Mass.pos _) _) (Real.exp_pos _).le (half_le hG (Mass.pos _) _)

theorem gate_anti (hG : matrixCube G (1/8)) {y : ℝ} (h : x ≤ y) (k l : Grid 4) :
    gate G y k l ≤ gate G x k l := by
  have hh (i : Grid 4) : gauss G (radiusTime y) (1/2) i ≤ gauss G (radiusTime x) (1/2) i := by
    have hu : 0 ≤ matrixForm G (periodicFrequency 1 i) := by
      simpa only [arg,one_mul] using arg_nonneg hG zero_lt_one i
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr h) 2)
        hu) (by norm_num))
  exact mul_le_mul (hh _) (hh _) (Real.exp_pos _).le (Real.exp_pos _).le

theorem gate_B (G : KineticMatrix) (x : ℝ) (k l : Grid 4) :
    port G x (0,l) (l,0) (k,0) (0,k) = gate G x k l := by
  have hz : shade G x (0,0) = 1 := by
    simp [shade,gauss,arg,matrixForm,periodicFrequency,gridPoint]
  rw [port,shade_join,hz,mul_one,mul_assoc,shade_join,shade_same]
  simp [gate,gauss,arg,matrixForm,periodicFrequency,gridPoint]

theorem gate_A (G : KineticMatrix) (x : ℝ) (k l : Grid 4) :
    port G x (k,l) (l,0) (0,k) (0,0) = gate G x k l := by
  rw [← gate_B]
  unfold port shade
  dsimp only
  ring

theorem combine {u v w y C H K : ℝ}
    (hu : K * |u-C*w| ≤ H) (hv : K * |v-C*y| ≤ H) (hk : 0 < K) :
    K * |u+2*v-C*(w+2*y)| ≤ 3*H := by
  rw [← abs_of_pos hk,← abs_mul] at hu hv ⊢
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp hu,abs_le.mp hv]

theorem pulse_cost {d : ℝ} (hi : Inputs V D a x) (hs : Stationary μ V x)
    (ha : a.ω = matrixSymbol z.matrix) (h : Rule z.matrix (radiusTime x) d)
    (hg : 1/2 ≤ Real.sqrt z.matrix.det) (hx : x ≤ 0) (k l : Grid 4) :
    gate z.matrix x k l * |pulse μ V D k l - factor μ V x *
      current z.matrix (radiusTime x) k l| ≤ 12 * fee μ V z x := by
  have hB := change_cost hi hs ha h hg hx (p:=(0,l)) (u:=(l,0)) (w:=(k,0)) (y:=(0,k))
    (by unfold balanced;dsimp;abel)
  have hA := change_cost hi hs ha h hg hx (p:=(k,l)) (u:=(l,0)) (w:=(0,k)) (y:=(0,0))
    (by unfold balanced;dsimp;abel)
  rw [gate_B] at hB
  rw [gate_A] at hA
  exact (combine hB hA (gate_pos _ _ _ _)).trans_eq (by ring)

theorem packet_cost (hG : matrixCube G (1/8)) (hi : Inputs V D a x)
    (μ : Measure Z) [IsProbabilityMeasure μ] (k l : Grid 4) :
    gate G x k l * |packet μ V k l| ≤ 3 * loadAt μ V 4 x := by
  have h₀ (p u w y : Frequencies) : port G x p u w y *
      |(c₄ μ V p u w y).re| ≤ loadAt μ V 4 x :=
    (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (port_pos _ _ _ _ _ _).le).trans
      (fourth_estimate hG hi μ p u w y)
  have hB := h₀ (0,l) (l,0) (k,0) (0,k)
  have hA := h₀ (k,l) (l,0) (0,k) (0,0)
  rw [gate_B,← abs_of_pos (gate_pos _ _ _ _),← abs_mul] at hB
  rw [gate_A,← abs_of_pos (gate_pos _ _ _ _),← abs_mul] at hA
  rw [← abs_of_pos (gate_pos _ _ _ _),← abs_mul]
  unfold packet
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp hB,abs_le.mp hA]

theorem packet_jump (hG : matrixCube G (1/8)) (hi : Inputs V D a x)
    {U D' : Z → UnitTorusOperator} (hj : Inputs U D' a x) (μ : Measure Z) [IsProbabilityMeasure μ] (k l : Grid 4) :
    gate G x k l * |packet μ V k l - packet μ U k l| ≤ 3 * rangeAt μ V U 4 x := by
  have h₀ (p u w y : Frequencies) : port G x p u w y *
      |(c₄ μ V p u w y - c₄ μ U p u w y).re| ≤ rangeAt μ V U 4 x :=
    (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (port_pos _ _ _ _ _ _).le).trans
      (jump_estimate hG hi hj μ p u w y)
  have hB := h₀ (0,l) (l,0) (k,0) (0,k)
  have hA := h₀ (k,l) (l,0) (0,k) (0,0)
  rw [gate_B,Complex.sub_re,← abs_of_pos (gate_pos _ _ _ _),← abs_mul] at hB
  rw [gate_A,Complex.sub_re,← abs_of_pos (gate_pos _ _ _ _),← abs_mul] at hA
  rw [← abs_of_pos (gate_pos _ _ _ _),← abs_mul]
  unfold packet
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp hB,abs_le.mp hA]

end FourPoint
end Critical.TwoLoop.Physical.Character

