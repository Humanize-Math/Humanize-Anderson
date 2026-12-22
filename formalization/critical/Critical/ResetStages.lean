import Critical.ResetSpatial
import Critical.ResetCost
import Critical.RollingThrough

/-! A schedule certificate consists of identities for the actual
updates, the microscopic time range, and the per-cell activation
bound. The rolling grid has a mask parameter distinct from the
integer part of the terminal physical length. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 65000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

def sheet (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (a : Course (Space Ω) m) (n : ℝ) (j : ℕ) :
    CellsData (Space Ω) (a.r.tiles j).n where
  label := (a.r.tiles j).label
  label_meas := (a.r.tiles j).meas
  m := m.amplitude W a.r a.a n j (a.pre j)
  m_meas := m.measurable W a.r a.a n j (a.pre j)
  range := m.range W a.r a.a n j (a.pre j)

def Paid (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (a : Course (Space Ω) m) (n : ℝ) (i : ℕ) : Prop :=
  ∀ j < i, (∫ z, weight ((sheet W a n j).m z) ∂supply P) ≤ price (a.r.t (j+1))

structure Schedule (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (a : Course (Space Ω) m) (n M : ℝ) : Prop where
  bottom : Real.exp (-6*a.N) ≤ a.τ
  left : a.N ≤ M
  right : M ≤ 2*a.N
  pos : 0 < n
  one : 1 ≤ n
  short : n ≤ M
  update : ∀ j z, (a.pre (j+1)).V z = (a.pre j).V z +
    Screen.correction q.setup.M (a.r.t (j+1)) (Sync.heat (a.r.pos (j+1)) pos)
      (Screen.multiplication ((sheet W a n j).m z))

theorem paid_of_safe (hs : priorSafe a P i)
    (hp : ∀ j < i, deviation a.i a.x a.τ (a.r.t (j+1)) ≤ price (a.r.t (j+1))) :
    Paid W a ⌊a.i.length⌋₊ i := by
  intro j hj
  apply weight_le (sheet W a ⌊a.i.length⌋₊ j)
  intro k
  have hr : (supply P).real (a.site j k).event ≤ price (a.r.t (j+1)) :=
    ((hs j hj).safe k).trans (hp j hj)
  refine (measureReal_mono (μ := supply P) ?_).trans hr
  intro z hz
  change ∃ v, (a.r.tiles j).label v = k ∧
    m.amplitude W a.r a.a ⌊a.i.length⌋₊ j (a.pre j) z v ≠ 0 at hz
  obtain ⟨v,hv,hh⟩ := hz
  exact m.activated W a.r a.a j (a.pre j) z ((a.r.tiles j).center k) v
    (by rw [← hv]; exact (a.r.tiles j).near v) hh

end Critical.Shield.Reset
