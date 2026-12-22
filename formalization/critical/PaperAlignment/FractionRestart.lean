import Critical.SpatialRestartPrior
import Critical.SpatialRestartAdaptive
import PaperAlignment.FractionCalibration

/-! Fixed-fraction version of SpatialRestartPrior and SpatialRestartAdaptive.
The full-trajectory center condition is replaced by safety through exp(-A/100). -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fraction_spatialRestartPriorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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

open scoped ENNReal

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ}

local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)

open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)

local instance fraction_spatialRestartPriorSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance fraction_spatialRestartPriorBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

variable {r : ℕ}

theorem fraction_prior_adaptive (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hh : 103 < m.H)
    (hβ : β ≤ 1/100000000) (h₃ : OffBall.Clipping W φ (crudePrice m+2) (B/2))
    (J R M θ : ℝ) :
    ∀ᶠ N in atTop, Covered W φ m B J R N → ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), ∀ {u₀ : ℕ}, s.FractionSafe w →
      ⌊A⌋₊ = u₀ → A = max N (u₀:ℝ) → w ∈ Plate β J A →
      ∀ {C a b : ℝ} (g : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64), |a| ≤ N → |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      let z := g.geometry d.fit hg hq
      let p := z.budget g.ready
      ∀ x : TangentV, let X := Tangent.Match.trial a b p.g x
      ∀ {j} (hj : j < p.J), let H := d.request p z.size x X j
        ∀ {E : Set (ℕ → Ω)} {u χ : ℝ} {r D f n : ℕ}, historyExponent m+61 ≤ u →
        d.PriorSlices hj X r D f n u H χ E → d.AdaptiveSlices hj X r D f n u H χ E := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((row_upper β M).and (cube_price M))
  filter_upwards [eventually_ge_atTop T,Shot.fraction_calibration W φ m J R hβ h₃,
    retention W φ m B hh] with N hL hsafe hret
  intro hv A s w d u₀ hA hB' hN' hP C a b' h' hg' hq h₄ hb' z p x X j hj H E u χ r D f n
    hu hst hx l hl hy
  obtain ⟨hC,hT'⟩ := hT A (hL.trans d.fit.low)
  obtain ⟨hhist,hrows⟩ := hst hx l hl hy
  refine ⟨?_,hrows⟩
  have hs : d.SafeCost := fun _ hi => hsafe hv hA hB' hN' d.room d.fit.high
    (d.radius_upper hi) (s.scheduled d.fit hβ hi) d.room.self_of_nhds
  have hlA : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hP.1
  have hw' : ‖w.2.1.2.1‖ ≤ 1 := (matched_bounds h' hg' hq h₄ hb' d.fit.low).2.2
  have hX : ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤
      Real.exp (13*A)*H := d.trial_request h' hg' hq h₄ hb' x hj.le

  have hH := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hX) (Real.exp_pos _)
  have hσ := (balancing_norm s.pos.le hx).trans hX
  exact d.old_selected_history hhist (hret d hlA hw') hs hH hX hσ
    (fun _ hi hk => d.nearby_charge h' hg' hq x X hj.le hi hk) hu (hC d.fit) (hT' d.fit).2.1

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fraction_spatialRestartAdaptiveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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

open scoped ENNReal

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ}

local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)

open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)

local instance fraction_spatialRestartAdaptiveSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance fraction_spatialRestartAdaptiveBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

open Alarm.OffBall

/-- Two old-block tests. Their allowances are measured before the
local addition of fresh directions. -/

theorem fraction_adaptive_relaxed (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hb : 0 < b) (K : ℝ)
    (hw : (4*(max 0 (sensor_exponent q m.H)+56)+4)/
      (frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos hb K).choose_spec.choose ≤ m.C)
    (hloc : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) (family : Alarm.Family m)
    (h₁ : OffBall.Clipping W φ 64 B) (h₂ : OffBall.Clipping W φ ((crudePrice m+2)+10) B)
    (h₃ : OffBall.Clipping W φ (crudePrice m+2) (B/2))
    (hclip : Clipping W φ (64*(plateDepth (frozenExponent q m.H K)).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (ha : SensorIdentity W φ m B)
    (hb' : HeatedPlates W φ m B (plateDepth (frozenExponent q m.H K)))
    (hc : RestartCover W φ m B K) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {χ : ℝ}, 0 < χ → ∀ (r D : ℕ), r+4 ≤ D → ∀ θ M : ℝ,
      ∀ᶠ N in atTop, Covered W φ m B J R N → ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      ∀ {u₀ : ℕ}, s.FractionSafe w → ⌊A⌋₊ = u₀ → A = max N (u₀:ℝ) →
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {C a b : ℝ} (g : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64), |a| ≤ N → |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      let z := g.geometry d.fit hg hq
      let p := z.budget g.ready
      ∀ x : TangentV, let X := Tangent.Match.trial a b p.g x
      ∀ {j} (hj : j < p.J), let H := d.request p z.size x X j
        ∀ {E : Set (ℕ → Ω)} {u : ℝ} {f n : ℕ}, 25 ≤ u →
        d.AdaptiveSlices hj X r D f n u H χ E → d.Relaxed hj X r D f n u H χ E := by
  have hp := active_energies W φ m hB hb K hw hloc family hclip hT hh hδ hβ hg ha hb' hc
  filter_upwards [hp,fraction_calibrated_all W φ m hB family h₁ h₂ h₃ hT hh hδ hβ hg] with R hp hcal
  filter_upwards [hp,hcal] with J hp hcal
  intro χ hχ r D hD θ M
  obtain ⟨T,hT'⟩ := eventually_atTop.mp <| (hp hχ θ).and
    ((restart_selected W φ m B M θ hχ hD).and (eventual_price D 15))
  filter_upwards [hcal,eventually_ge_atTop T,Shot.fraction_calibration W φ m J R hβ h₃,
    retention W φ m B hh,count_length θ,eventually_ge_atTop |M|]
    with N hcal hL hsafe hret hlen hM
  intro hv A s w d u₀ hA hB' hN' hP hS C a b' h' hg' hq h₄ hb' z p x X j hj H E u f n hu hst hx l hl hy
  obtain ⟨he,hc',hprice⟩ := hT' A (hL.trans d.fit.low)
  obtain ⟨hhist,hrows⟩ := hst hx l hl hy
  refine ⟨?_,hrows⟩
  have hs : d.SafeCost := fun _ hi => hsafe hv hA hB' hN' d.room d.fit.high
    (d.radius_upper hi) (s.scheduled d.fit hβ hi) d.room.self_of_nhds
  have hlA : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hP.1
  have hw' : ‖w.2.1.2.1‖ ≤ 1 := (matched_bounds h' hg' hq h₄ hb' d.fit.low).2.2
  have hX : ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤
      Real.exp (13*A)*H := d.trial_request h' hg' hq h₄ hb' x hj.le
  have hn : ((j+1:ℕ):ℝ) ≤ A := (Nat.cast_le.mpr (show j+1 ≤ Tangent.Radii.count N A θ from hj)).trans
    (hlen d.fit)
  have hc : ∀ i < j+1, ∀ hi : i ≤ Tangent.Radii.count N A θ, d.Calibrated hi :=
    fun _ _ hi => hcal hv d hA hB' hN' hP hS hq hi

  have hH := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hX) (Real.exp_pos _)
  have hσ := (balancing_norm s.pos.le hx).trans hX
  have reg := d.retained_register (r:=r) (hret d hlA hw') hs hj hl hP hn hc (hM.trans d.fit.low)
    (by linarith only [hu] : 10 ≤ u-15) hH hX hσ hprice
    (fun _ hi hk => d.nearby_charge h' hg' hq x X hj.le hi hk)
  exact hc' d h' reg (he d hP hS j) hhist

end Board
end Gauge
end Critical.Shield.Method.Vary
end
