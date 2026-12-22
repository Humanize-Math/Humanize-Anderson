import Critical.TangentSweepRuns
import Critical.TangentSweepCurrent
import Critical.TangentSweepRate
import Critical.TangentSweepPast
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepHandoffFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance sweepHandoffSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance sweepHandoffBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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


set_option maxHeartbeats 770000


open Alarm.OffBall

theorem sweep_handoff (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    {c : ℝ} (hc : 0 ≤ c) (hclip : Clipping W φ (256*(c+100)+10) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hloc : ∀ᶠ u in 𝓝[>] (0:ℝ), m.Localized u 1 K) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, 0 < n ∧
    ∀ (r : ℕ) (C θ M : ℝ), 2 ≤ θ*r → ∀ᶠ N in atTop,
    ∀ {A : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      d.DecisionSignals → d.SafeCost → d.Certified → w ∈ Plate β J A →
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      Nonempty (Gauge W φ m.half B A) →
      Room.SweepReady W φ m B J R A → Room.SweepReady W φ m.half B J R A →
      Room.SweepReady W φ m.half.half B J R A →
      ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64),
      ∀ {a b : ℝ} (ρ : State),
      let g := w.2.1.2.1
      let e := h.geometry d.fit hg hq
      let p := e.budget h.ready
      let T := d.physicalReadings
      let X := Tangent.Match.trial a b g (1,ρ)
      |a| ≤ N → |b| ≤ (2+C)*(g^2)^2 → |leading w.2.1| ≤ C →
      Matched (T.m 0) (T.b 0) C (leading w.2.1) N g a b →
      T.Initial p e.size a b → T.Iteration p e.size a b →
      T.matrix (Tangent.Radii.count N A θ) X = 0 →
      d.ActiveViews p e.size (1,ρ) X (2*(n+1)*r+1) →
      (∀ k ≤ Tangent.Radii.count N A θ, d.Scalable X (d.request p e.size (1,ρ) X k) c) →
      d.PulsePrices (frozenExponent q m.H K) (offsetGain 1/8) →
      ∀ {n₀ : ℕ}, ⌊A⌋₊ = n₀ → ∀ {K₀ K₁ K₂ : ℝ}, d.SweepHandoff n₀ J R C X K₀ K₁ K₂ := by
  obtain ⟨c₀,hu⟩ := under_control W φ m B family.profiles
  filter_upwards [sweep_past W φ m hB family hc hclip hT hh hδ hβ hg] with R hr
  filter_upwards [hr,eventually_gt_atTop 0] with J hJ hJ'
  obtain ⟨n,hn,hp⟩ := hJ
  refine ⟨n,hn,?_⟩
  intro r C θ M hr'
  obtain ⟨A₀,hp'⟩ := eventually_atTop.mp (hp (historyWidth (sweepLength n r)))
  filter_upwards [sweep_current W φ m B C θ M c (historyExponent m+16) K n r hc hr' hh hloc,
    Board.sweep_rate W φ m B,hu,eventually_ge_atTop A₀] with N hf hrate hu hN
  intro A w s d hs hsafe hcert hw hthrough hm h₁ h₂ h₃ h hg hq a b ρ g e p T X
    ha hb he hmatch hi ht hz hv hscale hprices n₀ hfloor K₀ K₁ K₂
  obtain ⟨E,hE,hp'',hcomp⟩ := hp' A (hN.trans d.fit.low) d hw hthrough
  have hclock : -Critical.Budget.a*A = -A/100 := by unfold Critical.Budget.a; ring
  have hcloud : d.SweepCloud n r c := fun l hl =>
    ⟨E,hE,hp'',fun z hz => hcomp l (by rwa [← hclock]) z hz.2⟩
  have hviews : d.ActiveViews p e.size (1,ρ) X (sweepLength n r) := by
    intro j hj k hk i hi hs'
    apply hv j hj k hk i hi
    have hlen : sweepLength n r = 2*(n+1)*r := by unfold sweepLength;ring
    rw [hlen] at hs'
    exact hs'.trans (Nat.add_le_add_left (Nat.le_succ _) _)
  have hcurrent := hf d hs hsafe hcert hw h hg hq ρ ha hb he hmatch hi ht hz hviews hscale
    hprices (hrate d hw (s.grid.firstFace (-Critical.Budget.a*A)+1)) hcloud
  obtain ⟨hpos,hunder⟩ := hu d hw.1 hg hq
  have hg' : ‖w.2.1.2.1‖ ≤ 1 := by rwa [Real.norm_of_nonneg hg.le]
  unfold SweepHandoff
  intro g' v hv₁ hv₂ hv k hk hl hu _
  exact d.sweep_runs hk X h hJ' hfloor hw hg' rfl hv hl hu hunder (hcurrent k hk hl) hm h₁ h₂ h₃

end Board
end Gauge
end Critical.Shield.Method.Vary
