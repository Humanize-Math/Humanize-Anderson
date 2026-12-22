import Critical.ClockProfileSegments
import Critical.ClockProfilePrefix
import FixedMass.PhysicalHeatModePairing
import FixedMass.PhysicalModeLipschitz
import FixedMass.PhysicalTerminalFourierDiagonal

/-! The isotropic heat removed from an endpoint costs only the square radius for any fixed cosine test. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}



open Shield.Alarm.Mass.Force
namespace Projection
variable {x : ℝ} (k : Grid 4)
local notation "w" => Real.exp x
local notation "Edge" => UnitTorus × UnitTorus


def wave (k : Grid 4) (p : Edge) : ℂ :=
  conj (torusOperatorModeFn 1 k p.1) * torusOperatorModeFn 1 k p.2

def rate (k : Grid 4) := squareSum (periodicFrequency 1 k)/8

theorem rate_pos : 0 ≤ rate k := by
  unfold rate squareSum
  positivity

theorem rate_neg : rate (-k) = rate k := by
  have hh : periodicFrequency 1 (-k) = -periodicFrequency 1 k := by
    ext i
    simp [periodicFrequency,gridPoint]
  simp [rate,squareSum,hh]

def read (x : ℝ) (k : Grid 4) (p : Edge) :=
  (Real.exp (rate k*radiusTime x) : ℂ) * wave k p

theorem read_cont (x : ℝ) : Continuous (read x k) :=
  continuous_const.mul
    ((Complex.continuous_conj.comp ((continuous_unitTorusOperatorModeFn k).comp continuous_fst)).mul
      ((continuous_unitTorusOperatorModeFn k).comp continuous_snd))

theorem read_zero (x : ℝ) (p : Edge) : read x 0 p = 1 := by
  simp [read,rate,squareSum,periodicFrequency,gridPoint,wave,torusOperatorModeFn]

theorem read_neg (x : ℝ) (p : Edge) : read x (-k) p = conj (read x k p) := by
  simp only [read,rate_neg,wave,torusOperatorModeFn_unit_neg,map_mul,Complex.conj_ofReal]

theorem wave_cos (p : Edge) :
    |(wave k p).re-1| ≤
      (torusOperatorModeLipschitzConstant k : ℝ)^2*dist p.1 p.2^2/2 := by
  let a := torusOperatorModeFn 1 k p.1
  let b := torusOperatorModeFn 1 k p.2
  have ha : ‖a‖ = 1 := norm_unitTorusOperatorModeFn k p.1
  have hb : ‖b‖ = 1 := norm_unitTorusOperatorModeFn k p.2
  have hl := (lipschitzWith_torusOperatorModeFn k).dist_le_mul p.1 p.2
  rw [dist_eq_norm] at hl
  have hr : ‖a-b‖^2 = 2*(1-(conj a*b).re) := by
    have hu := Complex.sq_norm a
    have hv := Complex.sq_norm b
    rw [ha,Complex.normSq_apply] at hu
    rw [hb,Complex.normSq_apply] at hv
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.conj_re,Complex.conj_im]
    nlinarith only [hu,hv]
  have hw := pow_le_pow_left₀ (norm_nonneg (a-b)) hl 2
  rw [hr,mul_pow] at hw
  change |(conj a*b).re-1| ≤ _
  rw [abs_le]
  constructor <;> linarith only [hw,hr,sq_nonneg ‖a-b‖,
    mul_nonneg (sq_nonneg (torusOperatorModeLipschitzConstant k : ℝ)) (sq_nonneg (dist p.1 p.2))]

end Projection

end Critical.TwoLoop.Physical
