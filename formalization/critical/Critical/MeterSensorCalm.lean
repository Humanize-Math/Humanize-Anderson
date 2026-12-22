import Critical.MeterSensorRoute
import Critical.TangentQuarticSlope
import Critical.TangentSlotNearCombined

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance meterSensorCalmFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000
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

variable {b : ℝ} {a : Plan b} {r : Method a.setup} {t : Gauge W φ r B A}
  {k n : ℕ} {X : TangentV}
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "rad" => Tangent.Radii.radius N A θ


/-- Control at late indices only requires the motion bound at the earlier sample. -/
def PulseSupply (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B K : ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/100000000 →
    ∀ᶠ A in atTop, ∀ {N M : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ i : ℕ, d.PulseSlope i (frozenExponent q m.H K)

def QuietOffer (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N θ M c F : ℝ) : Prop :=
  ∀ {A C : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
    w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
    d.SafeCost → d.Certified →
    ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
      {a b : ℝ}, |a| ≤ N → |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
    ∀ x : TangentV, ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
      let e := h.geometry d.fit hg hq
      let p := e.budget h.ready
      let X := Tangent.Match.trial a b p.g x
      let H := d.request p e.size x X j
      d.SilentTests X hj p.g H c F (163850*focusRatio m)

theorem PulseSupply.quiet (hs : PulseSupply W φ m B K) (hB : 0 < B)
    (hp : m.Profiles) (hloc : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K)
    (hh : 103 < m.H) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/100000000 →
      ∀ M : ℝ, ∃ c F : ℝ, 0 < c ∧ c*(163850*focusRatio m) ≤ 1/3200 ∧
        0 ≤ F ∧ nearThreshold m φ M ≤ F ∧
        ∀ᶠ N in atTop, QuietOffer W φ m B J R N θ M c F := by
  obtain ⟨ρ,hρ,hq⟩ := combined_silent W φ m hB hp K hloc hh
  obtain ⟨c₀,_,hcol⟩ := uniform_128 W φ m B hp
  have hd : 0 < 163850 * focusRatio m := by
    have := zero_lt_one.trans_le (focusRatio_ge m).1
    positivity
  filter_upwards [hs] with R hR
  filter_upwards [hR] with J hJ θ hθ hθ' M
  let c := min ρ ((1/3200)/(163850*focusRatio m))
  let F := max 1 (nearThreshold m φ M)
  refine ⟨c,F,lt_min hρ (div_pos (by norm_num) hd), (le_div_iff₀ hd).mp (min_le_right _ _),
    zero_le_one.trans (le_max_left _ _),le_max_right _ _,?_⟩
  obtain ⟨A₀,hA⟩ := eventually_atTop.mp (hJ hθ hθ')
  filter_upwards [eventually_ge_atTop A₀,hq hθ M c₀ (163850*focusRatio m),hcol]
    with N hn hq₀ hscale A C w s d hw hy hsc hcert h hg hcap a b ha hb x j hj
  have hw₀ : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hw.1
  exact hq₀ d (sensor_jets W φ m B) d.sensor_signals hw (le_max_left _ _)
    (le_max_right _ _) (min_le_left _ _) hj hsc hcert h hg hcap ha hb x
    (hscale d hsc hw₀ h hg hcap ha hb x hj.le) (fun _ => hA A (hn.trans d.fit.low) d hw hy _)

end Board
end Gauge
end Critical.Shield.Method.Vary
