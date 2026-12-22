import PaperAlignment.CommonAnchorKernels

/-! The reference resolvent as a contact in the physical Fourier coordinates.
The bounded change of the screening term does not alter the kinetic domain. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonRecenterUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance commonRecenterSpace : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {q' : Plan β} {m' : Method q'.setup}
variable {b : Course (Space Ω) m'} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open MatrixSmoothing
variable {σ A : ℝ} {hσ : 0 < σ} {hu : σ ≤ 1}

variable {f : UnitTorus → UnitTorusL2} {U : Reference y} {V : Reference z} {γ : ℝ}


open RealAxis RealAxis.HeatSymbol
namespace Reference

variable (p : Reference y)

def changedSample : Modes.Sample (Space Ω) where
  ref := y.b.ref
  V w := y.b.V w + (p.heat.L y.s - y.a.L y.s)
  meas u := (y.b.meas u).add (measurable_const (a := (p.heat.L y.s - y.a.L y.s) u))
  symm w u v := by
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
      inner_add_left,inner_sub_left,inner_add_right,inner_sub_right,y.b.symm,
      p.heat.sym_L,y.a.sym_L]

theorem changed_eq (w : Space Ω) :
    y.a.screened y.s (p.changedSample.A w) = p.operator w := by
  ext u : 1
  rw [operator,screened_apply,screened_apply,Sample.apply,Sample.apply]
  simp only [changedSample,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply]
  abel

def changed : Contact (Space Ω) (β/2) where
  s := y.s
  b := p.changedSample
  a := y.a
  principal := y.principal
  pos := half_pos y.pos
  gap w u := by
    have hh := p.lower w u
    rw [div_mul_eq_mul_div,div_le_iff₀ y.positive,mul_comm _ y.S,←p.changed_eq] at hh
    exact hh

theorem changed_G (w : Space Ω) : p.changed.G w = p.R w := by
  have hh : IsDomainInverse (p.operator w) (p.changed.G w) := by
    rw [←p.changed_eq]
    exact p.changed.inverse w
  exact hh.unique (p.inverse w)

theorem changed_difference (v : Reference y)
    (hσ : 0 < σ) (hu : σ ≤ 1) (w : Space Ω) (u : UnitTorus × UnitTorus) :
    paperHeatEntry p.changed hσ hu w u - paperHeatEntry v.changed hσ hu w u =
      ((y.S^3:ℝ):ℂ)*⟪leg y.a hσ hu y.positive u.1,
        (p.R w - v.R w) (leg y.a hσ hu y.positive u.2)⟫_ℂ := by
  rw [paperHeatEntry,paperHeatEntry,legEntry_eq,legEntry_eq,p.changed_G,v.changed_G]
  change ((y.S^3:ℝ):ℂ)*⟪leg y.a hσ hu y.positive u.1,
    (p.R w - y.a.shortGreen y.s) (leg y.a hσ hu y.positive u.2)⟫_ℂ -
    ((y.S^3:ℝ):ℂ)*⟪leg y.a hσ hu y.positive u.1,
    (v.R w - y.a.shortGreen y.s) (leg y.a hσ hu y.positive u.2)⟫_ℂ = _
  rw [←mul_sub,←inner_sub_right,←ContinuousLinearMap.sub_apply,sub_sub_sub_cancel_right]

end Reference
end Critical.Shield.Reset
