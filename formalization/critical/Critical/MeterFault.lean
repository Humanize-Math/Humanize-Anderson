import Critical.MeterStrike
import Critical.MeterReplay
import Critical.LocalFailures

/-! The two descriptions of the initial noise give exactly the same
failure probabilities, including the supremum over test centers. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

namespace Room

variable (h : s.Room w)

local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

def failure (j : ℕ) (z : Space Ω) (y : UnitTorus) :=
  let t := s.grid.t (j+1)
  let r := Real.sqrt t
  Screen.rayleigh (decisionMatrix) (Screen.form ((h.stage j).A z)) t (testing (m.width.B*r) y) <
    6*(10*q.setup.δ) ∧ (m.probes r).run (h.stage j) (decisionMatrix) t
      (m.C*(⌊A⌋₊:ℝ)*r) z y < 2*m.H

def localFailure (j : ℕ) (i : Fin (s.grid.tiles j).n) :=
  {z : Space Ω | ∃ y, dist y ((s.grid.tiles j).center i) ≤ Real.sqrt (s.grid.t (j+1)) ∧
    h.failure j z y}

def faultTape (j : ℕ) :=
  let t := s.grid.t (j+1)
  let r := Real.sqrt t
  Strike.zone (h.play j j) (decisionMatrix) (m.probes r) t (10*q.setup.δ)
    (m.width.B*r) (m.C*(⌊A⌋₊:ℝ)*r) m.H

theorem fault_meas (hj : j < s.grid.k) : MeasurableSet (h.faultTape j) :=
  Strike.zone_meas _ _ _ _ _ _ (s.grid.pos _) (mul_pos (by norm_num) q.setup.pos)
    (fun z => by
      rw [← h.decision_pick]
      exact (Frozen.above (hd₀) q.setup.small _).lower (s.grid.pos _) (h.play_gap hj z))
    (h.play_measurable j j)

theorem failed_iff (j : ℕ) (z : Space Ω) :
    h.deck j z ∈ h.faultTape j ↔ ∃ y, h.failure j z y := by
  simp only [faultTape,Strike.zone,mem_setOf_eq,Probes.run,h.play_eq,failure]

theorem clean_of_pass (j : ℕ) {z : ℕ → Ω}
    (hz : h.deck j (restore W z) ∉ h.faultTape j) : h.Clean j z := by
  intro y
  by_contra! h'
  exact hz ((h.failed_iff _ _).mpr ⟨y,h'⟩)

theorem deck_probability (j : ℕ) {E : Set (Tape j)} (he : MeasurableSet E) :
    (ν₀).real ((h.deck j ∘ restore W) ⁻¹' E) = (supply P).real (h.deck j ⁻¹' E) := by
  have hh : (ν₀).map (h.deck j ∘ restore W) = (supply P).map (h.deck j) :=
    m.restore_law W φ h.data.i s.grid j
  rw [Measure.real,Measure.real,← Measure.map_apply ((h.deck_measurable j).comp
    (restore_measurable W)) he,← Measure.map_apply (h.deck_measurable j) he,hh]

theorem fault_probability (hj : j < s.grid.k) :
    (ν₀).real ((h.deck j ∘ restore W) ⁻¹' h.faultTape j) ≤
      ∑ i, (supply P).real (h.localFailure j i) := by
  rw [h.deck_probability _ (h.fault_meas hj)]
  refine (measureReal_mono ?_).trans (measureReal_iUnion_fintype_le (h.localFailure j))
  intro z hz
  obtain ⟨y,hy⟩ := (h.failed_iff j z).mp hz
  exact mem_iUnion.mpr ⟨(s.grid.tiles j).label y,y,(s.grid.tiles j).near y,hy⟩

def clipTape : Set (Tape 0) :=
  (fun t => t 0) ⁻¹' bareLoss h.data.i B

theorem clip_meas : MeasurableSet h.clipTape :=
  (bareLoss_measurable h.data.i B).preimage (measurable_pi_apply 0)

theorem clip_probability :
    (ν₀).real ((h.deck 0 ∘ restore W) ⁻¹' h.clipTape) =
      (supply P).real (changed φ (Seed.copy W 0) (B/2) h.data.i) :=
  h.deck_probability 0 h.clip_meas

theorem dry_of_pass {z : ℕ → Ω} (hz : h.deck 0 (restore W z) ∉ h.clipTape) : h.Dry z := by
  change ¬ clampedPotential (B/2) h.data.i.strength h.data.i.ε
    (Resampling.field φ (Seed.copy W 0) h.data.i (restore W z)) ≠
    rawPotential h.data.i.strength h.data.i.ε
      (Resampling.field φ (Seed.copy W 0) h.data.i (restore W z)) at hz
  rw [restore_field] at hz
  rw [h.dry_iff]
  intro y
  have hb := (s.start 0).hb
  exact ((clampedPotential_eq_iff (half_pos hb).le _).mp (not_not.mp hz) y).trans_lt
    (div_lt_div_of_pos_right (half_lt_self hb) (sq_pos_of_pos h.data.i.positive))

end Room
end Gauge
end Critical.Shield.Method.Vary
