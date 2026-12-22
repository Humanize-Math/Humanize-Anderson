import PaperAlignment.CommonMask

/-! Resolvent form of the rescaled kernel difference. The two insertion
histories enter linearly, with opposite signs. -/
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

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



def PaidPoints (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (a : Course (Space Ω) m) (n : ℝ) (i : ℕ) : Prop :=
  ∀ j < i, PointwisePrice (supply P) (sheet W a n j) (price (a.r.t (j+1)))

theorem paid_points_record {L : ℝ} (h : AdmissibleRecord W φ q m L B J a)
    (hi : i ≤ a.r.k) (hs : priorSafe a P i) : PaidPoints W a ⌊a.i.length⌋₊ i := by
  have hp : ∀ j < i, deviation a.i a.x a.τ (a.r.t (j+1)) ≤ price (a.r.t (j+1)) := by
    obtain ⟨N,p,r,h,_,_,_,_,hx,_,rfl⟩ := h
    intro j hj
    exact price_at r j (hj.trans_le hi) h.hl h.hb h.high h.offset hx
  intro j hj
  apply pointwise_of_cells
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

structure PricedEntry (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (a : Course (Space Ω) m) (i : ℕ) (n M t : ℝ) (y : Contact (Space Ω) β)
    {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1) : Prop where
  schedule : Schedule W a n M
  face : Face a t i
  solution : Solution a i t y
  ready : PreparedEntry y t
  points : PaidPoints W a n i
  rms : ∀ x, ∀ τ : ℝ, 0 < τ → a.τ ≤ 9*τ → 24*Real.sqrt τ ≤ 1/2 →
    GoodRMS (supply P) (Shield.Spatial.heatResponse y hσ hu x) τ β M

end Critical.Shield.Reset
