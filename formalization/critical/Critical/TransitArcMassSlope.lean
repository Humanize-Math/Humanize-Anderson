import Critical.TransitArcPrepareMass
import Critical.TransitArcMassOffset
import Critical.TransitArcSlopeRange

noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

variable {u : Space Ω → UnitTorusL2}


open Trajectory.FirstContact LinearFlow
variable {b : Course (Space Ω) m} {n' t η : ℝ} {y z : Contact (Space Ω) β}
local notation "H" => UnitTorusL2


open Method.Vary.Gauge Method.Vary.Gauge.Shot Alarm.Mass.Force
variable {c d D E L : ℝ}

theorem mass_slope (P : ProbabilityMeasure Ω) (q : Plan β)
    (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ᶠ M in atTop, ∀ {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {m : Method q.setup} {a b : Course (Space Ω) m} {n n' i j t d c D L}
      {y z : Contact (Space Ω) β},
      Schedule W a n M → Schedule W b n' M → MassOffset a b d → Face b t j →
      Solution a i t y → Solution b j t z → Screen.Near y.a β → Paid W b n' j →
      t ≤ -(η*M)/2 → SwitchMoment P y a.τ t M η (400/β) D →
      ColumnRange P y t (columnCeiling β) L c →
      Meter.UpperSlope (supply P) (switchModes y t) (switchModes z t)
        (d*c) (Real.exp (-(η*M)/60)+|d| * L) := by
  filter_upwards [aggregate_before P q (400/β) hη hη'] with M h
  intro W m a b n n' i j t d c D L y z sa sb he hj hy hz hn hb ht' hu hc k hk
  let f := torusOperatorMode 1 k
  let p := Meter.refSum (RealAxis.HeatSymbol.time (-t)) 0 k
  let u := modeResponse y f p
  obtain ⟨F,hF,hg,hp⟩ := h sb hj.bound hb (hj.inside.1.trans ht') he.time (hu.column k hk)
  have ha := hy.symbol.trans (he.symbol.trans hz.symbol.symm)
  have ht := neg_injective (hy.time.trans hz.time.symm)
  let G := fun w => |‖u w‖^2 - c|
  have hi : Integrable G (supply P) := (hc.2 k hk).1
  refine ⟨mode_integrable P y hn q.short f p,fun w => F w + |d| * G w,
    hF.add (hi.const_mul _),fun w => add_nonneg
      ((sub_nonneg.mpr (sb.increasing u j w)).trans (hg w))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)),?_,?_⟩
  · intro w
    have hh : switchModes y t k w - switchModes z t k w ≤
        Energy b u j w - Energy a u i w := by
      have hh := y.fixed_diagonal_upper z hn q.short ha ht f p w
      rw [hy.phase,hz.phase] at hh
      exact hh
    have hd : d * (‖u w‖^2 - c) ≤ |d| * G w := by
      rw [← show |d * (‖u w‖^2 - c)| = |d| * G w from abs_mul _ _]
      exact le_abs_self _
    apply hh.trans
    have h₁ : Energy b u j w - Energy b u 0 w ≤ F w := hg w
    change Energy b u j w - Energy a u i w ≤ d*c + (F w + |d| * G w)
    linarith only [h₁,he.start u w,sa.increasing u i w,hd]
  rw [integral_add hF (hi.const_mul _),integral_const_mul]
  exact add_le_add hp (mul_le_mul_of_nonneg_left (hc.2 k hk).2 (abs_nonneg _))

end Critical.Shield.Reset
