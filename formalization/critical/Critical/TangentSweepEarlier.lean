import Critical.TangentSlotEarlier
import Critical.TangentSweepArms
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepEarlierFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2800000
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


def sweepMark (hi : i ≤ endIndex) (X : TangentV) (a : Contact (ℕ → Ω) β)
    (u c₀ : ℝ) (p : Ends) :=
  d.cross hi X
    (fun z => Shot.returned a (d.site hi) z (Alarm.Thermal.warmPulse u c₀ p.1))
    (fun z => Shot.returned a (d.site hi) z (Alarm.Thermal.warmPulse u c₀ p.2))

/-- The restarted term has a 128th moment with polynomial charge. The
only silent levels needed are those with insertion time less than
⌊A⌋² times one eighth of the earlier heat time. -/
theorem earlier_sweep (q : Plan β) :
    ∃ B₀ D γ : ℝ, 0 ≤ B₀ ∧ 0 < D ∧ 0 < γ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
      [Nonempty Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {m : Method q.setup}
      {N θ M A B : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M)
      {i l : ℕ} (hi : i ≤ Tangent.Radii.count N A θ) (X : TangentV)
      {c H : ℝ}, d.Scalable X H c → ReadySwitch s → 1/β ≤ Real.exp A →
      2 ≤ A → level s N θ i ≤ l → ∀ (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t → A^2*Real.exp t ≤ 1 → ∀ {u c₀ : ℝ},
      0 < c₀ → radiusTime u ≤ radiusTime t → 4*(d.site hi).S ≤ radiusTime u →
      radiusTime u ≤ 2*c₀ → (radiusTime t)^2 ≤ 2*radiusTime u*c₀ →
      ∀ p : Ends, ∀ {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ],
      μ ≤ (Seed.product P : Measure (ℕ → Ω)).restrict (d.room.self_of_nhds.safe (level s N θ i)) →
      (∀ᵐ z ∂μ, d.absent hi l t p z) →
        let a := d.room.self_of_nhds.contact hl ht
        Capped μ 128 (d.sweepMark hi X a u c₀ p)
          (B₀*A^10*(radiusTime t/(d.site hi).S)^5*d.charge hi X/radiusTime t^3 +
            crossFee A c D γ (d.site hi).S*H) := by
  obtain ⟨D,κ,γ,hD,hκ,hγ,h⟩ := Room.sweep_legs q
  refine ⟨D^2*radialCost hκ,D,γ,mul_nonneg (sq_nonneg _) (radialCost_nn hκ),hD,hγ,?_⟩
  intro Ω _ _ _ P W φ m N θ M A B w s d i l hi X c H hc hr hβ ha hil hl t ht hs hR u c₀ h₀' hu hb hd ht₀
    p μ _ hμ hv a
  have hh : radiusTime t = a.S := by
    change radiusTime t = RealAxis.HeatSymbol.time (-t)
    rw [RealAxis.HeatSymbol.time,neg_neg]
    rfl
  have hf := h d.room.self_of_nhds hil hl (s.scheduled d.fit d.small hi).arc ht
    ha hs hR h₀' (hu.trans_eq hh) hb hd (by rw [←hh]; exact ht₀)
  exact hc.transported hi hr hβ hD hκ hγ hμ hR
    (hv.mono fun z hz => hf z p.1 (hz p.1 (.inl rfl)))
    (hv.mono fun z hz => hf z p.2 (hz p.2 (.inr rfl)))

end Board
end Gauge
end Critical.Shield.Method.Vary
