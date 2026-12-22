import PaperAlignment.EarlierFocusedRitz
import PaperAlignment.EarlierRatePhysical

/-! The diagonal comparison is valid simultaneously at all observation points, without resampling on the exterior. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierBriefWarmGatesUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

open Alarm.OffBall Alarm.Selection

theorem SensorSetup.brief_rate_diagonal {u : ℝ} (g : SensorSetup W φ m B K u)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000) :
    ∃ G L : ℝ, 1 ≤ G ∧ 1 ≤ L ∧
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop,
    ∀ {A θ C M : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x →
      Through (s.sample x) P (-β*A) (2*R) →
      ∃ (E : Set (ℕ → Ω)) (F : ℝ), MeasurableSet E ∧
        (ν₀).real E ≤ 3 * Real.exp (-(5*(plateDepth (frozenExponent q m.H K)).val)*A) ∧
        ∀ {k : ℕ}, k < Tangent.Radii.count N A θ → ∀ {y : ℝ},
        Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
        ∀ e : s.Shot y, ∀ z ∉ E,
          d.RateGates e 0 z z 0 K F G L 1 (Room.focusedExponent m) := by
  obtain ⟨G,hG⟩ := pair_differential ψ_smooth 2
  obtain ⟨L,hL⟩ := family.probe_differential (K^2/(10*q.setup.δ))
  refine ⟨G,L,hG.positive,(hL 1).positive,?_⟩
  obtain ⟨hc,_⟩ := Room.power_inputs W φ m hB family
    (ζ₀:=plateDepth (frozenExponent q m.H K)) g.spatial_plus hT hh hδ hβ
  have hK : sensorWidth W φ m B K ≤ m.C := (le_max_right _ _).trans g.width
  have hs : DecisionJets W φ m B := sensor_jets W φ m B
  have hfixed := Room.charged_horizon W φ m hB family K hc hT hh hδ hβ hs hK g.localized
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually hfixed] with R hf
  filter_upwards [ht.eventually hf] with J hf
  obtain ⟨n,γ,c,C,hγ,hc,hC,hf⟩ := hf
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 ((Room.focused_gate_upgrade g).and hf)
  filter_upwards [eventually_ge_atTop N₀] with N hn
  intro A θ C' M x s d h hx hrun
  obtain ⟨hr,hf⟩ := hN₀ A (hn.trans d.fit.low)
  let t := Tangent.Radii.count N A θ
  let a := s.scheduled d.fit d.small (le_refl t)
  let h₀' := d.room.self_of_nhds
  have ht' : s.grid.logPoint (level s N θ t) < -β*A :=
    a.arc.1.trans_lt ((d.radius_upper (le_refl t)).trans_lt
      (by linarith only [mul_le_mul_of_nonneg_right hβ s.pos.le,s.pos]))
  obtain ⟨E,hE,hp,hgood⟩ := hf h₀' a.bound ht' hx hrun
  refine ⟨E,Real.exp (saving γ n*A),hE,hp,?_⟩
  intro k hk y hl hu e z hz
  have hkt := (d.shot_between hk hl hu).2.2.trans (d.level_le (le_refl t) hk h)
  apply hr d e (ξ:=max 0 (historyExponent m+22))
  intro j hj v _
  have p := hgood z hz
  have hp := p.2.1.panels _ (hj.trans_le hkt)
  refine ⟨p.1,hG,hL,hp,hp,le_rfl,rfl,?_,?_⟩
  · simpa using hL.nonneg
  intro u _
  simp

#print axioms SensorSetup.brief_rate_diagonal


end Board
end Gauge
end Critical.Shield.Method.Vary
end