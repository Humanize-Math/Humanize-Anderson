import Critical.ShortLocalWords

/-! Composition at w and Mw. Both resolvent rows are priced by
the same spatial gap, as is the entire resolvent-change input. -/
noncomputable section
namespace Critical.ShortTest.ShortAt.Locality
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open Trajectory.FirstContact Decay RealAxis.HeatSymbol Shield.Alarm.Mass
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 475000

variable {l : C(UnitTorus,ℝ)} {S T : UnitTorusOperator} {δ κ w M N K c B : ℝ}


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {D ξ a₁ C : ℝ} {b : Record.Band φ W N D ξ a₁}
  (y : ShortAt b w) (y' : ShortAt b (stretch N*w))
  (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box) (ω : Ω × ℝ)

local notation "d₀" => y.random hw h₁ z
local notation "M₀" => stretch N
local notation "Q₀" => quarter w z
local notation "B₀" => cutWeight hw N
local notation "T₀" => Sides.T Q₀ (B₀)

theorem rows (hz : reference b.p = a z) (hu : stretch N*w ≤ 1) (hk : 0 < κ) (hc : c ≤ 1)
    (h : Paid N κ C δ K)
    (hr : Range (Decay.radial 0 (stretch N*w) κ) (stretch N*w) C δ B)
    (hW : Pair (Decay.radial 0 (stretch N*w) κ) (ShortLift.R w (y.G ω)) (2/δ))
    (hR : Pair (Decay.radial 0 (stretch N*w) κ) (y'.upper ω) (2/δ*(stretch N)^2)) :
    Rows (Lhs (w := w) y' hw z ω (B₀)) (Rhs b hw z (B₀)) (middleCut N w) N K ∧
    y.Distant hw h₁ z ω (T₀) c := by
  obtain ⟨hq,hg,hj,ho⟩ := hr.factors z hw b
  have hq' := hq.mono h.qt
  have hg' := hg.mono h.free
  have hj' := hj.mono h.large
  have ho' := ho.mono h.part
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact left_tail hw hu hk h (left_pair h.free hq' hg' (hR.mono h.upper) ho')
  · rw [Rhs,right_eq]
    exact paid_rows hw hu hk h (right_pair h.free hq' hg' hj' ho')
  intro u
  have he : (d₀).W ω * (1+y.Dstar*(d₀).K') * (T₀) =
      far (Q₀) (K' w M₀ z) (removal b hw z) (ShortLift.R w (y.G ω)) * (B₀) := by
    rw [← (y.factor hw z hz).1,far_eq]
    rfl
  rw [he]
  exact paid_distant hw hu hk h (far_pair h.free hq' hj' ho' (hW.mono h.lower)) hc u

end Critical.ShortTest.ShortAt.Locality
