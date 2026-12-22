import Critical.TransitRecord

/-! The first complete dyadic time is in the first physical
strip, including when it coincides with the initial time. Its
location in the partition is independent of the displaced mass. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSplitInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Descent
variable {i : Cutoff} {k : ℕ} (p : Descent W φ m B i k)
    (hi : 1 ≤ i.length) (hk : k < i.last)

abbrev firstStrip := p.chain 0 (by have := hk; omega : 0 < i.last+1-k)

include hi in
theorem first_cut :
    ∃ j < (p.firstStrip hk).n, -scale i.last ∈ (p.firstStrip hk).arc j := by
  obtain ⟨hl,hu⟩ := i.dyadic hi
  apply (p.firstStrip hk).covers
  · simp only [Nat.zero_add,Cutoff.stopLength]
    exact ⟨neg_le_neg hl,by linarith only [hu]⟩
  have he := (p.firstStrip hk).stop
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h,(p.firstStrip hk).start,Nat.zero_add,Cutoff.stopLength,Cutoff.stopLength] at he
  linarith only [he,hl,scale_pos i.last]

def cutIndex := (p.first_cut hi hk).choose

theorem cut_valid :
    p.cutIndex hi hk < (p.firstStrip hk).n ∧
      -scale i.last ∈ (p.firstStrip hk).arc (p.cutIndex hi hk) :=
  (p.first_cut hi hk).choose_spec

def upperState (x : ℝ) : State :=
  (p.firstStrip hk).piece (Trajectory.Body.entry i x) (p.cutIndex hi hk) (-scale i.last)

theorem upper_continuous : Continuous (p.upperState hi hk) :=
  ((p.firstStrip hk).continuous_data (p.cut_valid hi hk).2).comp (entry_cont i)

end Descent

end Critical.Shield.Method.Vary
