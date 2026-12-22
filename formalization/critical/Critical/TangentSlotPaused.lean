import Critical.TangentSlotViews
import Critical.TangentSlotSurveyClip
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotPausedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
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

local instance slotPausedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotPausedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Alarm.OffBall

def PausedTrials (r D f n : ℕ) (χ K : ℝ)
    (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (a b c F : ℝ) : Prop :=
  let z := h.geometry d.fit hg hq
  let p := z.budget h.ready
  ∀ x : TangentV, let X := Tangent.Match.trial a b p.g x
    ∀ j, ∀ hj : j < p.J, let H := d.request p z.size x X j
      d.LocalTests X hj p.g H c F ∧ d.PointRoute X j p.g H ∧
        d.Relaxed hj X r D f n (slotExponent q m.H K) H χ
          ((h₀).frozenCloud (level s N θ (j+1)) n (f+2+2*(4*n)))


theorem grant_relaxed {r D f n : ℕ} {χ : ℝ} {a b c F : ℝ}
    (h : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    (ht : d.PausedTrials r D f n χ K h hg hq a b c F)
    (hv : ∀ {k}, k ≤ endIndex →
      d.FrozenSurvey k f n (slotExponent q m.H K) χ (frozenExponent q m.H K+1)
        ((h₀).frozenCloud (level s N θ k) n (f+2+2*(4*n)))) :
    d.RelaxedTrials r D f n χ (frozenExponent q m.H K+1) h hg hq a b c F := by
  intro x X j hj H
  obtain ⟨hx,hp,hd⟩ := ht x j hj
  have he : 24 ≤ slotExponent q m.H K := by
    unfold slotExponent
    linarith only [slot_exponent m K]
  refine ⟨hx,hp,(h₀).frozenCloud (level s N θ (j+1)) n (f+2+2*(4*n)),
    slotExponent q m.H K,he,hv (k:=j+1) hj,hd⟩

theorem paused_slots (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (hB : 0 < B) (m : Method q.setup) (K : ℝ) :
    let L := max (frozen_window W φ q.setup.pos B zero_lt_one K
      (add_nonneg (le_max_left 0 (frozenExponent q m.H K)) (by norm_num : (0:ℝ) ≤ 26))).choose
      ((4*(max 0 (sensor_exponent q m.H)+56)+4)/
        (frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos zero_lt_one K).choose_spec.choose)
    L ≤ m.C →
    (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K) → Alarm.Family m →
    OffBall.Clipping W φ 64 B → OffBall.Clipping W φ ((crudePrice m+2)+10) B →
    OffBall.Clipping W φ (crudePrice m+2) (B/2) →
    OffBall.Clipping W φ (64*(plateDepth (frozenExponent q m.H K)).val) B →
    TalentiSharpSobolev4 → 103 < m.H →
    q.δ ≤ β → β ≤ 1/100000000 → (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
    Collar.normalized m → DecisionJets W φ m B → ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, 0 < n ∧ ∃ χ > 0, ∀ (r D f q₀ q₁ : ℕ), 1 ≤ f → ∀ θ M : ℝ,
      f+2+2*(4*n)+3 ≤ D → pdepth θ (f+2+2*(4*n)) ≤ r →
      ∀ᶠ N in atTop, Covered W φ m B J R N → ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      ∀ {u₀ : ℕ}, ActiveCenter W φ m B J R N u₀ w → ⌊A⌋₊ = u₀ → A = max N (u₀:ℝ) →
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      d.DecisionSignals → d.SafeCost → ∀ {C a b : ℝ} (g : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64), |a| ≤ N → |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      ∀ c F, d.PausedTrials r D f n χ K g hg hq a b c F →
        d.SlotTrials q₀ q₁ g hg hq a b c F := by
  intro L hw hloc family h₁ h₂ h₃ h₄ hT hh hδ hβ hg hnorm hjets
  have hprev := relaxed_views W φ q hB m.H zero_lt_one K (m:=m)
    rfl hw hloc family h₁ h₂ h₃ h₄ hT hh hδ hβ hg hnorm hjets
  have hcover := slot_survey W φ m hB family K h₄ hT hh hδ hβ hg
  filter_upwards [hprev,hcover] with R hR hcov
  filter_upwards [hR,hcov] with J hJ hcv
  obtain ⟨n,hn,χ,hχ,hf⟩ := hcv
  refine ⟨n,hn,χ,hχ,?_⟩
  intro r D f q₀ q₁ hfe θ M hD hr
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (hf f)
  filter_upwards [hJ hχ r D f n q₀ q₁ hfe θ M hD hr,eventually_ge_atTop N₀]
    with N hN hv
  intro hc A s w d u₀ hA hB' hN' hP hS he hs C a b h' hg' hq ha hb c F ht
  exact hN hc d hA hB' hN' hP hS he hs h' hg' hq ha hb c F
    (d.grant_relaxed h' hg' hq ht (hN₀ A (hv.trans d.fit.low) d he hP hS))

end Board
end Gauge
end Critical.Shield.Method.Vary

