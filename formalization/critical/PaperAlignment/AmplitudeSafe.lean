import PaperAlignment.AmplitudeRoom

/-! Mask clipping and the Rayleigh/probe exclusion are invariant
under the same coupled rotation that gives the resolvent identity. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance amplitudeSafeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Critical.Amplitude FreeSum Pulse
variable {r : Axes} {z z' : ℕ → Ω}

variable {h} {d : ℝ} (ht : h.RotatedTape r z z') (hm : SymmetricProbes m)
  (hd : SymmetricKernel m.d.φ) (hg : G w.2.1 = Amplitude.principal d)

include ht in
theorem RotatedTape.clip :
    h.deck 0 (restore W z') ∉ h.clipTape ↔ h.deck 0 (restore W z) ∉ h.clipTape := by
  rw [ht 0]
  have hb := (s.start 0).hb
  simp only [clipTape,Set.mem_preimage,bareLoss,Set.mem_setOf_eq]
  rw [not_not,not_not,clampedPotential_eq_iff (half_pos hb).le,
    clampedPotential_eq_iff (half_pos hb).le]
  constructor
  · intro hu y
    have hh := hu (r.back.act y)
    simp only [rotateTape,ContinuousMap.comp_apply,onTorus,ContinuousMap.coe_mk,r.act_back] at hh
    exact hh
  · intro hu y
    exact hu (r.act y)

include ht hm hd hg in
theorem RotatedTape.fault (k : ℕ) :
    h.deck k (restore W z') ∈ h.faultTape k ↔ h.deck k (restore W z) ∈ h.faultTape k := by
  rw [h.failed_iff,h.failed_iff]
  have hb := ht.hamiltonian hm hd hg k
  let δ := 10*q.setup.δ
  have hδ : 0 < δ := mul_pos (by norm_num) q.setup.pos
  have ha : AxisHeat r (Frozen.fixed hδ q.setup.small) :=
    principal_axisHeat r (d:=1-δ/64) (Frozen.cube hδ q.setup.small)
  have he (y : UnitTorus) :
      h.failure k (restore W z') (r.back.act y) ↔ h.failure k (restore W z) y := by
    have hu := s.grid.pos (k+1)
    have hw := Real.sqrt_pos.mpr hu
    simp only [failure,run_rotation hm ha (h.stage k) hu hw hb,hb.rayleigh ha hu]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨r.act y,(he _).mp (by rwa [r.back_act])⟩
  · rintro ⟨y,hy⟩
    exact ⟨r.back.act y,(he y).mpr hy⟩

include ht hm hd hg in
theorem RotatedTape.safe (k : ℕ) :
    z' ∈ h.safe k ↔ z ∈ h.safe k := by
  simp only [Room.safe,Set.mem_compl_iff,Set.mem_union,Set.mem_preimage,Function.comp_apply,
    Set.mem_iUnion,ht.fault hm hd hg,not_or,ht.clip]

#print axioms RotatedTape.safe
end Room
end Gauge
end Critical.Shield.Method.Vary
