import Critical.AnnulusFreeTape

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularCplStateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 830000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)


def MovedTape (x : UnitTorus) (z z' : ℕ → Ω) : Prop :=
  ∀ k, h.deck k (restore W z') = move x (h.deck k (restore W z))

variable {h} {x : UnitTorus} {z z' : ℕ → Ω}

theorem MovedTape.transports (ha : h.MovedTape x z z') (hm : MovingProbes m) (k : ℕ) :
    Transports x ((h.stage k).A (restore W z)) ((h.stage k).A (restore W z')) := by
  rw [← h.play_eq,← h.play_eq,ha k]
  exact (hm.replay s.grid h.symbol s.rolling_good.2.1.1 k h.data.i B h.data.c h.data.kinetic x
    (h.deck k (restore W z)) (transport_matrix h.cube x) k).2

theorem MovedTape.potential (ha : h.MovedTape x z z') (hm : MovingProbes m) (k : ℕ)
    (f : UnitTorusL2) :
    s.potentialAt k w z' (torusTranslationIsometry x f) =
      torusTranslationIsometry x (s.potentialAt k w z f) := by
  rw [← h.play_current,← h.play_current]
  change (h.play k k).V (h.deck k (restore W z')) _ = _
  rw [ha k]
  exact (hm.replay s.grid h.symbol s.rolling_good.2.1.1 k h.data.i B h.data.c h.data.kinetic x
    (h.deck k (restore W z)) (transport_matrix h.cube x) k).1 f

theorem MovedTape.clip (ha : h.MovedTape x z z') :
    h.deck 0 (restore W z') ∉ h.clipTape ↔ h.deck 0 (restore W z) ∉ h.clipTape := by
  rw [ha 0]
  have hb := (s.start 0).hb
  simp only [clipTape,Set.mem_preimage,bareLoss,Set.mem_setOf_eq]
  rw [not_not,not_not,clampedPotential_eq_iff (half_pos hb).le,
    clampedPotential_eq_iff (half_pos hb).le]
  constructor
  · intro hu y
    have hh := hu (y+x)
    simp only [move,Record.Point.translateField,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      add_sub_cancel_right] at hh
    exact hh
  · intro hu y
    exact hu (y-x)

theorem MovedTape.fault (ha : h.MovedTape x z z') (hm : MovingProbes m) (k : ℕ) :
    h.deck k (restore W z') ∈ h.faultTape k ↔ h.deck k (restore W z) ∈ h.faultTape k := by
  rw [h.failed_iff,h.failed_iff]
  have ht := ha.transports hm k
  have he (y : UnitTorus) : h.failure k (restore W z') (y+x) ↔ h.failure k (restore W z) y := by
    have hr (a : RealAxis.HeatSymbol) (R : ℝ) :
        (m.probes (Real.sqrt (s.grid.t (k+1)))).run (h.stage k) a (s.grid.t (k+1)) R
          (restore W z') (y+x) =
        (m.probes (Real.sqrt (s.grid.t (k+1)))).run (h.stage k) a (s.grid.t (k+1)) R
          (restore W z) y := by
      unfold Probes.run
      apply congrArg score
      funext i
      rw [hm _ (Real.sqrt_pos.mpr (s.grid.pos _)),ht.reading a (s.grid.pos _)]
    simp only [failure,hr,ht.rayleigh _ (s.grid.pos _)]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y-x,(he _).mp (by rwa [sub_add_cancel])⟩
  · rintro ⟨y,hy⟩
    exact ⟨y+x,(he y).mpr hy⟩

theorem MovedTape.safe (ha : h.MovedTape x z z') (hm : MovingProbes m) (k : ℕ) :
    z' ∈ h.safe k ↔ z ∈ h.safe k := by
  simp only [Room.safe,Set.mem_compl_iff,Set.mem_union,Set.mem_preimage,Function.comp_apply,
    Set.mem_iUnion,ha.fault hm,not_or,ha.clip]

end Room
end Gauge
end Critical.Shield.Method.Vary
