import PaperAlignment.BlockEstimate
import Critical.SpatialKernelGauge
import FixedMass.Talenti

/-! Discharge the survey, scarcity, and activation assumptions.
Only the prescribed cap along the earlier arcs will be needed. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000

variable {β : ℝ}
open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}
open Method Method.Vary Alarm.OffBall Alarm.OffBall.Source Method.MeanPath Reset

theorem paper_preceding (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L : ℝ) (hl : 0 ≤ L+1)
    (d : Family m) (hh : 103 < m.H) (hb : 0 < B)
    (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000) :
    ∀ᶠ l in atTop, ∀ J : ℝ, ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
      AdmissibleRecord Wn φ q m L B J a →
      BeforeCap P ((rateAt l).height φ β J) a → priorSafe a P a.r.k := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨K,hK,hm,hk⟩ := alarm_budget q.beta hu
  have hk' : 8*(10*q.setup.δ)*K < 1/100 := by
    have hh : q.setup.δ ≤ β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh])
      (zero_le_one.trans hK)) hk
  filter_upwards [uniform_closed Wn φ m L hl d hb hT] with l he
  intro J
  obtain ⟨e,h,hmean⟩ := he J
  filter_upwards [Method.MeanPath.trusted hl hb d hh hK hk' hT h (hmean K hm)] with N hN
  intro a ha hr hc
  suffices hs : ∀ j ≤ a.r.k, priorSafe a P j from hs _ le_rfl
  intro j hj
  induction j with
  | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | succ j ih =>
    exact hN a ha hr _ hj (hc.prefix hj (ih (Nat.le_of_succ_le hj)))

end Critical.Shield.Spatial
