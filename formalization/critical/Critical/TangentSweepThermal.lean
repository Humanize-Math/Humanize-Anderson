import Critical.TangentSweepReady
import Critical.TangentSweepSlot
import Critical.TransitFineTrack

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepThermalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 120000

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

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

variable {b : ℝ} {a : Plan b} {r : Method a.setup} {t : Gauge W φ r B A}
  {k n : ℕ} {X : TangentV}
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "rad" => Tangent.Radii.radius N A θ

open Shot.Sparse



theorem sweep_thermal (hk : k ≤ endIndex) (X : TangentV) (hr : Regime C N θ)
    (t : Gauge W φ r B A) (he : Prefix s t) (hP : w ∈ Plate b J A)
    (hg : ‖w.2.1.2.1‖ ≤ 1) (hx : X.1 = 1)
    (hv : ‖direction (reverseVelocity (r₀) w.2.1.2.1 X)‖ ≤ Real.exp (8*A))
    (hlo : Real.exp (-A/88) ≤ rad k) (hhi : rad k ≤ Real.exp (-A/90))
    {c : ℝ} (hu : d.UnderControl c) (hf : d.FineCurrent hk X)
    (hready : Room.SweepReady W φ r B J R A) :
    d.ThermalTo hk X t R K := by
  obtain ⟨n,M₁,hd⟩ := hready t
  unfold ThermalTo
  intro v hw h y p _ hy hbefore _ _ g l _ _ i hi hi'
  let j := t.grid.firstFace y
  let i₀ := t.grid.firstFace (Real.log (rad k))
  let V := Shot.Sparse.velocity h v (d.follow h hk X)
  have hl : i₀ ≤ i := Nat.le_add_right _ _
  have hk' : i₀ < t.grid.k := hl.trans_lt hi'
  have hex : Real.log (rad k) ≤ -A/90 := (Real.log_le_iff_le_exp
    ((Real.exp_pos _).trans_le hlo)).mpr hhi
  have he' : Real.log (rad k) < -β*A := by
    linarith only [hex,s.pos,mul_le_mul_of_nonneg_right d.small s.pos.le]
  have hw' := d.combined_bound h hw hk'.le hk X hd.balance hP.1 hg hv
  have hb := (d.filtered_charge hk hx hv he h hw g he' (hu hk hlo X hx hv)).operator.measured
  have ht := h.sweep_tick g v V hk' hd.large hd.balance.account hd.balance.large hv hw' hb
    (d.fine_current hk hx hv he h hw g he' hf)
  have hs := d.sweep_combined h hw hi'.le hk X hd.balance hP.1 hg hv (hd.source h hw hP.1) hd.gain
  have hz := hs.mono_measure (Measure.restrict_mono (h.heat_safe hi.le) le_rfl)
  obtain ⟨E,hE,hp,hz'⟩ := hd.sparse hw hP p hy hbefore
  have hV : ∀ᵐ z ∂((ν₀).restrict (h.safe j)), h.Follows z v (fun a => V a z) i₀ j :=
    d.follow_silent hr p h hw he hk X hlo hhi
  exact h.sweep_slot hi' v V p.bound hl hi hd.wall hd.sharp hd.rate hd.balance.account
    hd.balance.large hv hz hV hk' ht hE hp hz' (hd.price v)

end Board
end Gauge
end Critical.Shield.Method.Vary
