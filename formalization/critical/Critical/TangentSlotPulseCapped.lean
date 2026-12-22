import Critical.TangentSlotPulseLine
import Critical.TangentSlotPulseGuard
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotPulseCappedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance slotPulseCappedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotPulseCappedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

open Shot
local notation "PT" => UnitTorus × UnitTorus
local notation "Dᵣ" => UnitTorusDomain
local notation "ℓ₀" => level s N θ k
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => Real.sqrt (s.grid.t (ℓ₀+1))
local notation "window₀" => A^4*(t₀)
local notation "size₀" => A^3*(rad k)



variable {d}
theorem Scalable.supplied128 (h : d.Scalable X H c)
    (hi : i ≤ endIndex) (hl : l ≤ s.grid.k) :
    Capped ν₀ 128 (d.supplied X hi l) (2*(Real.exp (c*A)*H)) := by
  let a := Shot.factor A (r₀) w.2.1.2.1 X
  obtain ⟨Y,hY,hy⟩ := (h.2.1 l hl).sub (h.2.2 hi l hl) (by decide)
  rw [two_mul]
  refine ⟨Y,hY,?_⟩
  have he (T : Op) : (a:ℂ) • T = a • T := by
    refine ContinuousLinearMap.ext fun f => ?_
    simp only [ContinuousLinearMap.smul_apply,Complex.coe_smul]
  filter_upwards [hy] with z hz
  simp only [Board.supplied, Room.correctedJet]
  rw [he]
  exact hz


variable (d)
theorem pulse_capped (hs : d.DecisionSignals) (hi : i ≤ endIndex) (X : TangentV) (h : Regime C N θ)
    (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l)
    (hil : indices i ≤ l) (hu : radiusTime t ≤ A^o*(d.site hi).S)
    {D γ : ℝ} (hd : 0 < D) (hγ : 0 < γ)
    (hw : ∀ z x, WarmLeg ((h₀).contact hl ht) z x A D γ)
    {E : Set (ℕ → Ω)} (he : E ⊆ (h₀).safe l) (hL : 0 ≤ L)
    (hgr : ∀ k ∈ Finset.Ico (indices i) l,
      Guard ((ν₀).restrict E) ((h₀).frozen_touch k) (d.frozenSensor hi X k) L)
    (hscale : d.Scalable X H c) (p : PT) :
    Capped ((ν₀).restrict E) 128
      (fun z => Reading.jump ((h₀).contact hl ht) z (d.supplied X hi l z-d.force hi hi X z) p)
      ((2*D^2*(q.setup.M*A^o)) * ((q.setup.loss.K*A)*(sensorBudget m (gateWidth A o)*L))+
        D^2*Real.exp (-(γ*A^2))*(4*(Real.exp (c*A)*H))) := by
  have ha := s.pos
  have hw' : 0 ≤ gateWidth A o := by unfold gateWidth; positivity
  obtain ⟨Y,hY,hb,hy⟩ := d.pulse_guards hs hi X hl he p.2 hw' hL hgr
  have h₁ := hscale.supplied128 hi hl
  have h₂ := hscale.supplied128 hi (s.scheduled d.fit d.small hi).bound
  rw [d.supplied_level] at h₂
  obtain ⟨U,hU,hU'⟩ := (h₁.sub h₂ (by decide)).mono_measure
    (Measure.restrict_le_self (s:=E))
  have hB := hb.scale (2*D^2*(q.setup.M*A^o))
  have hC := hU.scale (D^2*Real.exp (-(γ*A^2)))
  have hM := q.setup.nonneg
  rw [Real.norm_of_nonneg (by positivity)] at hB
  rw [Real.norm_of_nonneg (by positivity),←add_mul,show (2:ℝ)+2=4 by norm_num] at hC
  refine ⟨_,hB.add hC (by decide),?_⟩
  have hh : ∀ᵐ z ∂(ν₀).restrict E, z ∈ (h₀).safe l :=
    ae_mono (Measure.restrict_mono he le_rfl) (ae_restrict_mem ((h₀).safe_meas hl))
  filter_upwards [hh,hU',ae_restrict_of_ae (d.pulse_line hi X h hl ht hil hu hd hγ hw)]
    with z hz hz' hz''
  refine (hz'' hz p (fun k => Y k z) (fun k hk => hY k hk z)
    (fun k hk => hy k hk z)).trans ?_
  rw [←mul_assoc (2*D^2)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hz' (by positivity))

end Board
end Gauge
end Critical.Shield.Method.Vary
