import Critical.SpatialRestartAdaptive
import Critical.TangentDuoFlat
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentDuoAdaptivespatialRestartAdaptiveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance tangentDuoAdaptivespatialRestartAdaptiveSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance tangentDuoAdaptivespatialRestartAdaptiveBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

open Alarm.OffBall

theorem flat_adaptive (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hb : 0 < b) (K : ℝ)
    (hw : (4*(max 0 (sensor_exponent q m.H)+56)+4)/
      (frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos hb K).choose_spec.choose ≤ m.C)
    (hloc : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) (family : Alarm.Family m)
    (hclip : Clipping W φ (64*(plateDepth (frozenExponent q m.H K)).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (ha : SensorIdentity W φ m B)
    (hb' : HeatedPlates W φ m B (plateDepth (frozenExponent q m.H K)))
    (hc : RestartCover W φ m B K) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {χ : ℝ}, 0 < χ → ∀ (r D : ℕ), r+4 ≤ D → ∀ θ M : ℝ,
      ∀ᶠ N in atTop, ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      d.SafeCost → d.Certified → w ∈ Plate β J A →
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ {C : ℝ}, Regime C N θ → ∀ {X : TangentV} {H : ℝ}, d.FlatScale X H →
      ∀ {j} (hj : j < Tangent.Radii.count N A θ),
        ∀ {E : Set (ℕ → Ω)} {u : ℝ} {f n : ℕ}, 25 ≤ u →
        d.AdaptiveSlices hj X r D f n u H χ E → d.Relaxed hj X r D f n u H χ E := by
  have hp := active_energies W φ m hB hb K hw hloc family hclip hT hh hδ hβ hg ha hb' hc
  filter_upwards [hp] with R hp
  filter_upwards [hp] with J hp
  intro χ hχ r D hD θ M
  obtain ⟨T,hT'⟩ := eventually_atTop.mp <| (hp hχ θ).and
    ((restart_selected W φ m B M θ hχ hD).and (eventual_price D 15))
  filter_upwards [eventually_ge_atTop T,retention W φ m B hh,count_length θ,eventually_ge_atTop |M|]
    with N hL hret hlen hM
  intro A s w d hs hcert hP hS hw' C h' X H hscale j hj E u f n hu hst hx l hl hy
  obtain ⟨he,hc',hprice⟩ := hT' A (hL.trans d.fit.low)
  obtain ⟨hhist,hrows⟩ := hst hx l hl hy
  refine ⟨?_,hrows⟩
  have hlA : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hP.1
  have hX := hscale.velocity
  have hn : ((j+1:ℕ):ℝ) ≤ A := (Nat.cast_le.mpr (show j+1 ≤ Tangent.Radii.count N A θ from hj)).trans
    (hlen d.fit)
  have hc : ∀ i < j+1, ∀ hi : i ≤ Tangent.Radii.count N A θ, d.Calibrated hi :=
    fun _ _ hi => hcert _ hi

  have hH := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hX) (Real.exp_pos _)
  have hσ := (balancing_norm s.pos.le hx).trans hX
  have reg := d.retained_register (r:=r) (hret d hlA hw') hs hj hl hP hn hc (hM.trans d.fit.low)
    (by linarith only [hu] : 10 ≤ u-15) hH hX hσ hprice
    (fun i _ hk => hscale.all r i (hk.trans hj.le))
  exact hc' d h' reg (he d hP hS j) hhist

end Board
end Gauge
end Critical.Shield.Method.Vary


