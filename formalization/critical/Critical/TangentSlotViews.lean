import Critical.TangentSlotTrial
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotViewsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1060000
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

local instance slotViewsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotViewsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Alarm.OffBall
variable {b : ℝ}

def RelaxedTrials (r D f n : ℕ) (χ U : ℝ)
    (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (a b c F : ℝ) : Prop :=
  let z := h.geometry d.fit hg hq
  let p := z.budget h.ready
  ∀ x : TangentV, let X := Tangent.Match.trial a b p.g x
    ∀ j, ∀ hj : j < p.J, let H := d.request p z.size x X j
      d.LocalTests X hj p.g H c F ∧ d.PointRoute X j p.g H ∧
        ∃ (E : Set (ℕ → Ω)) (u : ℝ), 24 ≤ u ∧ d.FrozenSurvey (j+1) f n u χ U E ∧
          d.Relaxed hj X r D f n u H χ E

theorem relaxed_views (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (hB : 0 < B) (h : ℝ) (hb : 0 < b) (K : ℝ) :
    let L := max (frozen_window W φ q.setup.pos B hb K
      (add_nonneg (le_max_left 0 (frozenExponent q h K)) (by norm_num : (0:ℝ) ≤ 26))).choose
      ((4*(max 0 (sensor_exponent q h)+56)+4)/
        (frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos hb K).choose_spec.choose)
    ∀ {m : Method q.setup}, m.H = h → L ≤ m.C →
    (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) → Alarm.Family m →
    OffBall.Clipping W φ 64 B → OffBall.Clipping W φ ((crudePrice m+2)+10) B →
    OffBall.Clipping W φ (crudePrice m+2) (B/2) →
    OffBall.Clipping W φ (64*(plateDepth (frozenExponent q h K)).val) B →
    TalentiSharpSobolev4 → 103 < m.H →
    q.δ ≤ β → β ≤ 1/100000000 → (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
    Collar.normalized m → DecisionJets W φ m B → ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {χ : ℝ}, 0 < χ → ∀ (r D f n q₀ q₁ : ℕ), 1 ≤ f → ∀ θ M : ℝ,
      f+2+2*(4*n)+3 ≤ D → pdepth θ (f+2+2*(4*n)) ≤ r →
      ∀ᶠ N in atTop, Covered W φ m B J R N → ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      ∀ {u₀ : ℕ}, ActiveCenter W φ m B J R N u₀ w → ⌊A⌋₊ = u₀ → A = max N (u₀:ℝ) →
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      d.DecisionSignals → d.SafeCost → ∀ {C a b : ℝ} (g : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64), |a| ≤ N → |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →

      ∀ c F, d.RelaxedTrials r D f n χ (frozenExponent q h K+1) g hg hq a b c F →
        d.SlotTrials q₀ q₁ g hg hq a b c F := by
  intro L m hm hw hloc family h₁ h₂ h₃ h₄ hT hh hδ hβ hg hnorm hjets
  filter_upwards [relaxed_previous W φ q hB h hb K hm hw hloc family h₁ h₂ h₃ h₄ hT hh hδ hβ hg]
    with R hR
  filter_upwards [hR] with J hJ
  intro χ hχ r D f n q₀ q₁ hf θ M hD hr
  filter_upwards [hJ hχ r D f n (2*q₀*q₁+1) hf θ M hD hr,view_prices W φ m B hnorm hh q₀ q₁]
    with N hN hv
  intro hc A s w d u₀ hA hB' hN' hP hS he hs C a b' h' hg' hq ha hb' c F ht
  refine hv d he hs (by linarith only [s.pos,hP.1]) h' hg' hq ha hb' c F ?_
  intro x X
  constructor
  · intro j hj l hl i hi hi'
    obtain ⟨_,_,E,u,hu,hrep,hst⟩ := ht x j hj
    exact hN hc d hA hB' hN' hP hS h' hg' hq ha hb' x hj hu hrep
      (fun h => (hjets h (s.scheduled d.fit d.small hj).bound).1) hst l hl i hi hi'
  intro j hj H
  exact ⟨(ht x j hj).1,(ht x j hj).2.1⟩

end Board
end Gauge
end Critical.Shield.Method.Vary

