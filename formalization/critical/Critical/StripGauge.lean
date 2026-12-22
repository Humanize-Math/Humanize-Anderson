import Critical.StripRecord
import Critical.RadialRegular

/-! A common microscopic mesh for all masses arriving at a prescribed
length. Existence is uniform over all bodies at that length. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

structure Gauge (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B N : ℝ) where
  pos : 0 < N
  large : 256 ≤ N
  step : β ≤ 10*q.δ
  start : ∀ x : State, Start φ (Seed.copy W 0) q.setup (2+1) B N (record pos x).i
  width : Fits q.setup N ⌊N⌋₊ m.width.B
  grid : Mesh q.setup N (micro (2+1) B (record pos 0).i)

namespace Gauge

theorem exists_large (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), β ≤ 10*q.δ →
      ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N) := by
  obtain ⟨B₀,_,h⟩ := start_large (β := β) φ (Seed.copy W 0)
  filter_upwards [eventually_ge_atTop B₀] with B hB
  intro q m hd
  obtain ⟨T,ht⟩ := h B hB q.setup (2+1) (by norm_num)
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (256:ℝ),
    fits q.setup m.width.B] with N hN hn hf
  have hp : 0 < N := by linarith
  have hs (x : State) := ht N hN (record hp x).i (record_length hp x).ge
    (by rw [record_length]; linarith) (record hp x).size.strength
  have hw := hf _ (record_length hp 0).ge
  rw [record_length] at hw
  exact ⟨⟨hp,hn,hd,hs,hw,(hs 0).grid_exists.some⟩⟩

variable (s : Gauge W φ m B N)

def mesh (x : State) : Mesh q.setup N (micro (2+1) B (record s.pos x).i) :=
  { s.grid with
    start := by rw [s.grid.start,micro,micro,record_length,record_length] }

def sample (x : State) : Course (Space Ω) m :=
  course W φ q m (record s.pos x) (s.mesh x) (s.start x) (record s.pos x).c

theorem at_length (x : State) : (s.sample x).i.length = N := record_length s.pos x

theorem fits_at (x : State) : Fits q.setup N ⌊(record s.pos x).i.length⌋₊ m.width.B := by
  rw [record_length]
  exact s.width

end Gauge
end Critical.Shield.Method.Vary
