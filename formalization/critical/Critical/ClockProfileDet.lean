import Critical.ClockProfileScheme
import Critical.LoopFactor

/-! Determinant endpoints and linear kinetic trace agree to second order. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}



open Return.Difference

theorem determinant_bound {Z : KineticMatrix}
    (hg : 0 < Real.sqrt G.det) (hG : matrixCube G (1/8))
    (hZ : ∀ i j, |Z i j| ≤ a) (ha : a ≤ 1/64) :
    |(Real.sqrt (G+Z).det/Real.sqrt G.det-1)/2 - (G⁻¹*Z).trace/4| ≤ 428*a^2 ∧
    |(Real.sqrt (G+Z).det/Real.sqrt G.det-1)/2| ≤ 9*a := by
  have hp := Real.sqrt_pos.mp hg
  have hn := (abs_nonneg _).trans (hZ 0 0)
  obtain ⟨V,hV,he⟩ := Return.Difference.factor hp Z
  have hw := relative_size le_rfl hG hV hZ
  have hv : G⁻¹*Z = V := by
    rw [← hV,← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp.ne'),Matrix.one_mul]
  have ht := Endpoint.sqrt_det_remainder (t := 2*a) (by positivity)
    (by linarith only [ha]) hw
  have hb : |V.trace| ≤ 4*(2*a) := by
    have hu := trace_cost_entry (V := V) (Z := 0) (M := 2*a)
      (by intro i j; simpa only [Matrix.zero_apply,sub_zero] using hw i j)
    simpa only [Matrix.trace_zero,sub_zero] using hu
  rw [hv,he,mul_div_cancel_left₀ _ hg.ne']
  constructor
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp ht]
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp ht,abs_le.mp hb,mul_le_mul_of_nonneg_right ha hn,hn]

def shift (r : v.Retained) (j : ℕ) (t : ℝ) :=
  matrix (fun k => M r j k t)

theorem shift_bound (hg : 0 < Real.sqrt G.det) (hG : matrixCube G (1/8))
    (hZ : ∀ i k, |shift r j d i k| ≤ a) (ha : a ≤ 1/64) :
    |terminal r j G d - T r j G d| ≤ 428*a^2 ∧ |terminal r j G d| ≤ 9*a :=
  determinant_bound hg hG hZ ha

end Critical.TwoLoop.Physical
