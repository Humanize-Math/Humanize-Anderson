import Critical.TransitArcLegGroup

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance legRouteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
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

namespace Room

variable (h : s.Room w)
local instance legRouteSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance legRouteBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Channel
open scoped ScoreNoise

open Tangent.Cylindrical.Local


open LinearFlow.Meter Shield.Alarm.OffBall
attribute [local instance] dual


variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {x : State}
  {a L₀ a₀ : Coordinates.Kinetic} {t ξ σ κ C D₀ : ℝ} {Y : (ℕ → Ω) → Operator}
  {p : Seed.Cover (Real.sqrt t)} {hr : 0 < t/512}


theorem twin_tests (h : s.Room (-A,x,0)) (hj : j ≤ s.grid.k)
    (d : h.RawMotion j Γ I) (hA : 1 ≤ A)
    (hu : (motionBudget s:ℝ)*‖h.combined (coord (j+1)) j‖ ≤ (β/2)^2 * Shot.speed m A)
    (ha : LinearFlow.Meter.Safe (s.gridPhase j x) t a K) (hx : ‖a₀‖ ≤ 1/8)
    (q₀ : KernelReader W Y) (hk : 0 < κ) (hw : FlatWindow κ ξ N)
    (hc : 0 ≤ C) (hd : 0 < D₀) (hC : C ≤ legLimit ξ N) (hD : D₀ ≤ legLimit ξ N)
    (hi : TwinColumn s j x p hr hx ha.origin.small L₀ N C D₀ κ)
    (hl : ∀ u, ∀ hv : u ∈ Ioo (0:ℝ) 1, TwinColumn s j x p hr hx
      (ha u (Ioo_subset_Icc_self hv)).small (-a) N C D₀ κ)
    (he : TwinMotion d p hr a Y σ C D₀ κ) :
    Nonempty (Shot.KernelTests s (s.gridPhase j x) t a L₀ Y N ξ σ) := by
  obtain ⟨c,hc₀,⟨e⟩,hm⟩ := d.source_reads hA hj hu (h.phase_potential j)
  have heq : c.corrected (s.gridPhase j x) t a Y = d.marked t a Y := by
    rw [Shot.Source.corrected,hc₀]
    rfl
  have hq (u) (hv : u ∈ Ioo (0:ℝ) 1) := e.marked_reader hm q₀
    (h.kernelReader hj ha.origin) ha.origin (h.kernelReader hj (ha u (Ioo_subset_Icc_self hv)))
    (ha u (Ioo_subset_Icc_self hv))
  refine ⟨⟨κ,hk,hw,C,D₀,hc,hd,hC,hD,p,hr,c,
    h.twin_column hj ha.origin hx hi,
    fun u hv => h.twin_column hj (ha u (Ioo_subset_Icc_self hv)) hx (hl u hv),?_,?_⟩⟩
  · intro u hv
    obtain ⟨r⟩ := hq u hv
    rw [heq] at r ⊢
    exact (he.response u hv).rows r
  intro u hv
  obtain ⟨r⟩ := hq u hv
  rw [heq] at r ⊢
  exact (he.mixed u hv).rows
    ((r.scaleBy (refSum t (line a u) 0:ℂ)).left (stripJet flatLeg t (line a u) (-a)))

end Room
end Gauge
end Critical.Shield.Method.Vary
