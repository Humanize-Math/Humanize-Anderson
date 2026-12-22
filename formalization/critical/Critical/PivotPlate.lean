import Critical.PivotArc

/-! A visited point and its limiting center both belong to the
same enlarged closed length interval. The plate has a fixed grid. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pivotPlateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}


private theorem loose_twice (hj : 0 < J) (h : Loose β J (-w.1) w.2.1) :
    Trajectory.Body.Safe β (2*J) (-w.1) w.2.1 := by
  apply Loose.safe _ (by positivity)
  rwa [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem Site.plate (h : Site W φ m B J R N L n w) (hj : 0 < J) :
    w ∈ Gauge.Plate β J (max N (n:ℝ)) := by
  obtain ⟨_,_,hh⟩ := h.gauge
  have ha := hh.valid
  have hu : n ≤ ⌊max N (n:ℝ)⌋₊ := Nat.le_floor (le_max_right _ _)
  have he : (n:ℝ) ≤ ⌊max N (n:ℝ)⌋₊ := by exact_mod_cast hu
  exact ⟨max_le h.bottom (by linarith only [h.range.1.2]),by linarith only [he,h.range.1.1],
    loose_twice hj ⟨ha.toInside,ha.bound.le,ha.clock,ha.small⟩⟩

theorem NearSite.plate (h : NearSite W φ m B J R N n w) (hj : 0 < J) (hn : 0 < N) :
    w ∈ Gauge.Plate β J (max N (n:ℝ)) := by
  refine ⟨h.bottom,?_,loose_twice hj (h.valid hn)⟩
  exact h.limit (f := fun u => -u.1) (g := fun _ => (⌊max N (n:ℝ)⌋₊:ℝ)+1)
    (by fun_prop) continuousAt_const (fun hs => (hs.plate hj).2.1)

theorem NearSite.floor_eq (h : NearSite W φ m B J R N n w) (hn : 0 < N) :
    ⌊max N (n:ℝ)⌋₊ = n ∨ N = (n:ℝ)+1 := by
  obtain ⟨u,L,hL⟩ := h.exists
  have hh : N ≤ (n:ℝ)+1 := by linarith only [hL.range.1.1,hL.bottom]
  rcases hh.eq_or_lt with he|hl
  · exact Or.inr he
  exact Or.inl ((Nat.floor_eq_iff (hn.trans_le (le_max_left _ _)).le).mpr
    ⟨le_max_right _ _,max_lt hl (by linarith)⟩)

end Critical.Shield.Method.Vary
