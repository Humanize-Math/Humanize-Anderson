import Critical.TransitArcGreenEarly
import Critical.TransitArcGreenLate
import Critical.TangentDuoCalibrated
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitArcGreenTogetherFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 475000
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

open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}


open Even.Pieces
variable {n D : ℕ}

open Shot.Backheat Room Alarm.OffBall.Source
local notation "pair" => ((ℕ → Ω) × (ℕ → Ω))
local notation "site₀" => d.site (j:=j)


variable {D₁ : ℝ}
open Critical.Collar.Profile (layouts)

def LateRows (hj : j < endIndex) (X : TangentV) (H c : ℝ) (D o : ℕ) : Prop :=
  forward (r₀) w.2.1.2.1 X ≠ 0 → A^(28+o)*s.startTime < (rad j)^2 → ∃ ρ ≤ rad j/A^13, d.LocalRows hj X ρ H c D

theorem green_observed (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (hf : Family m) (hp : m.Profiles)
    {ζ₀ : Spatial.Deep.Depth} (hc : Clipping W φ (64*ζ₀.val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {χ : ℝ}, 0 < χ →
      ∀ (D o : ℕ) (θ M : ℝ), ∀ᶠ N in atTop, ∀ {A C : ℝ} {w : Input} {s : Gauge W φ m B A}
      (d : Board s w N θ M),
      w ∈ Plate β J A → ⌊-w.1⌋₊ = ⌊A⌋₊ →
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
        Tangent.Radii.radius N A θ j ≤ Tangent.Radii.radius N A θ (j+1) →
        (Tangent.Radii.radius N A θ (j+1))^2/(Tangent.Radii.radius N A θ j)^2 ≤ N^(1/10000:ℝ) →
        ∀ {u c : ℝ}, d.DecisionSignals →
        d.room.self_of_nhds.FrozenCells (level s N θ (j+1)) χ u →
        256*(c+2)+1 ≤ u → 256*(c+2)+1 ≤ 8*ζ₀.val →
        d.SafeCost → d.Certified → Regime C N θ → ‖w.2.1.2.1‖ ≤ 1 →
        ∀ {X : TangentV} {H : ℝ}, d.FlatScale X H → d.LateRows hj X H c D o →
      (∀ p : PT, Bound (d.pointLaw (j+1)) 128
        (fun z => Reading.report (d.site hj.le).positive (d.current (k:=j+1) hj.le hj X z) p)
        (N^(1/100:ℝ)*H)) →
      (∀ p : PT, eLpNorm (d.transferJump hj X p) 128 (d.pointLaw (j+1)) ≤
        ENNReal.ofReal (N^(-1/5:ℝ)*H/2)) → d.GreenObserved X j H := by
  filter_upwards [late_pressure W φ m hb hf hc hT hh hδ hu hg (greenChoice q),
    eventually_gt_atTop (0:ℝ)] with R hR hr
  filter_upwards [hR, Room.supply_cold W φ m hb hf hT hh (by linarith only [hδ,q.beta]) hu hg hr]
    with J hJ he
  obtain ⟨C₀,hC₀,hc'⟩ := he
  intro χ hχ D o θ M
  filter_upwards [hc', hJ hχ hC₀.le D, green_localized W φ m B hχ D,
    early_observed W φ m hb hp (28+o) θ M,retention W φ m B hh,
    eventually_ge_atTop (bufferPrice m φ B),eventually_ge_atTop (2/χ)] with N hE hL ht he hret hB hn
  intro A C w s d hw hfloor ht' j hj hl hratio u c hsig hcell hu' hζ hs hC hreg hw' X H hX hrows hold hjump
  have he' := he d hw hj hratio hs (fun i _ => hC i) hreg hw' hX
  rcases le_or_gt ((Tangent.Radii.radius N A θ j)^2) (A^(28+o)*s.startTime) with hearly|hlate'
  · exact he' (Or.inl hearly) hold hjump
  by_cases hx : forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X = 0
  · have hw₀ : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hw.1
    exact he' (Or.inr ⟨hx,hret d hw₀ hw'⟩) hold hjump
  obtain ⟨ρ,hρ,hrows⟩ := hrows hx hlate'
  have hlate := (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (d.fit.positive.le.trans d.fit.low) (Nat.le_add_right 28 o))
    s.startTime_pos.le).trans hlate'.le
  have hsmall : d.room.self_of_nhds.FrozenCells (level s N θ j) χ u :=
    fun l hℓ => hcell l (hℓ.trans_le (d.level_le hj (Nat.le_succ j) hreg))
  have hP := hL hE d hw hfloor ht' hj hl hratio hsig hsmall hu' hζ hρ hlate
  have hk := d.restart_level_open hj.le
  obtain ⟨hb₀,_⟩ := late_buffer s ((Nat.zero_le _).trans_lt hk) (hB.trans d.fit.low)
    (d.fit.pos hj.le) hlate
  have hχ' : 2 ≤ χ*A := (div_le_iff₀' hχ).mp (hn.trans d.fit.low)
  have ha : 1 ≤ A := by linarith only [s.large]
  have hap := s.pos
  have hw₁ := d.lens_window (j:=j+1) hj hχ' ((max_le hb₀ hρ).trans
    (div_le_div_of_nonneg_right hl (by positivity)))
  intro _
  refine ht d hj hreg hsig hratio hcell hu' ?_ hP hX.nonneg hrows hold hjump
  intro l hℓ htime
  exact hw₁ l hℓ (htime.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha
    (by decide : 1 ≤ 24)) (s.grid.pos _).le))

end Board
end Gauge
end Critical.Shield.Method.Vary
