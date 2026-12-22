import Critical.FastColumnSpectrum

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastColumnStepsSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance fastColumnStepsOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

def momentVector (d : Modes.Sample Ω) (t : ℝ) (a L : Coordinates.Kinetic)
    (P : Ω → Op) (σ : ℝ) (z : Ω) :=
  marked (torusOperatorMode 1 0) (refSum t a 0) (motion d t a L P σ z)

/-- The three cross spectra of the marked velocity, with the extra
term coming from the variation of the screening multiplier. -/
def heatBands (μ : Measure Ω) (X : Ω → ℝ) (d : Modes.Sample Ω)
    (s t : ℝ) (a : Coordinates.Kinetic) (k : I) :=
  (refShift s a k - refShift t a k) * cycle μ X (vector d t a 0) (vector d s a 0) k

def motionBands (μ : Measure Ω) (X : Ω → ℝ) (d : Modes.Sample Ω)
    (s t : ℝ) (a L : Coordinates.Kinetic) (P : Ω → Op) (σ : ℝ) (k : I) :=
  let v := vector d s a 0
  let u := vector d t a 0
  let p := momentVector d s a L P σ
  let q := momentVector d t a L (changeScreen d s t a P) σ
  (refShift s a k - refShift t a k) * (cycle μ X q v k + cycle μ X u p k) +
    (slopeAt s a L k - slopeAt t a L k) * cycle μ X u v k

namespace FiniteColumn
variable (f : FiniteColumn F) (g : FiniteColumn G) {v : I → ℝ}

include f g in
theorem cycle_delta (hw : Summable w) (hv : Summable v) (hx : MemLp X 2 μ) :
    HasSum (fun k => (v k-w k) * cycle μ X F G k)
      (cov μ X (fun z => -quadratic (harmonics w - harmonics v) (F z) (G z))) := by
  have he : (fun z => -quadratic (harmonics w - harmonics v) (F z) (G z)) =
      (fun z => quadratic (harmonics v) (F z) (G z)) -
      (fun z => quadratic (harmonics w) (F z) (G z)) := by
    funext z
    simp only [Pi.sub_apply,quadratic,ContinuousLinearMap.sub_apply,inner_sub_right,
      Complex.sub_re,neg_sub]
  rw [he,cov_swap,cov_diff (f.product_lp g _) (f.product_lp g _) hx,cov_swap μ _ X,
    cov_swap μ _ X]
  refine ((f.cycle_sum g hv hx).sub (f.cycle_sum g hw hx)).congr_fun fun k => ?_
  rw [sub_mul]

end FiniteColumn

namespace Secure
variable (h : Secure d s a H) (g : Secure d t a M)

def mark_column (L : Coordinates.Kinetic) (hp : Mark P) (σ : ℝ) :
    FiniteColumn (momentVector d s a L P σ) :=
  let C : OpMoment (fun _ (_ : Ω) => screenJet s a L) := OpMoment.fixed continuousOn_const
  let Y := (hp.envelope.scaled σ⁻¹).sub ((h.frozen.mul C).mul h.frozen)
  let m := Envelope.fixed (Ω := Ω) (f := fun _ => refSum s a 0) continuousOn_const
  FiniteColumn.freeze (s := 0) ((Y.act (Envelope.const (torusOperatorMode 1 0))).weight m)
    (left_mem_Icc.mpr zero_le_one)

include h g

theorem heat_bands (hx : MemLp X 2 μ) :
    HasSum (heatBands μ X d s t a) (cov μ X (heatFlow d s t a)) :=
  (g.column 0).cycle_delta (h.column 0)
    (shift_sum g.positive g.small) (shift_sum h.positive h.small) hx

theorem motion_bands (hx : MemLp X 2 μ) (L : Coordinates.Kinetic) (hp : Mark P) (σ : ℝ) :
    HasSum (motionBands μ X d s t a L P σ) (cov μ X (heatMark d s t a L P σ)) := by
  let v := h.column 0
  let u := g.column 0
  let p := h.mark_column L hp σ
  let q := g.mark_column L (h.transport_mark g hp) σ
  let C := screen t a - screen s a
  let J := screenJet t a L - screenJet s a L
  let Y := fun z => quadratic C (momentVector d t a L (changeScreen d s t a P) σ z)
    (vector d s a 0 z)
  let Z := fun z => quadratic C (vector d t a 0 z) (momentVector d s a L P σ z)
  let T := fun z => quadratic J (vector d t a 0 z) (vector d s a 0 z)
  have he : heatMark d s t a L P σ = (-Y)+(-Z)+(-T) := by
    ext z
    change -(Y z + Z z + T z) = -Y z + -Z z + -T z
    ring
  have hy : MemLp (-Y) 2 μ := (q.product_lp v C).neg
  have hz : MemLp (-Z) 2 μ := (u.product_lp p C).neg
  have ht : MemLp (-T) 2 μ := (u.product_lp v J).neg
  rw [he,cov_sum_right (hy.add hz) ht hx,cov_sum_right hy hz hx]
  have hw := shift_sum g.positive g.small
  have hv := shift_sum h.positive h.small
  have hj := u.cycle_delta v (slopeAt_sum g.positive g.small L)
    (slopeAt_sum h.positive h.small L) hx
  refine (((q.cycle_delta v hw hv hx).add (u.cycle_delta p hw hv hx)).add hj).congr_fun
    fun k => ?_
  simp only [motionBands,mul_add]

end Secure
end Critical.LinearFlow.Meter

