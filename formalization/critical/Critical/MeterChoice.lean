import Critical.MeterBlock

/-! Local choice at a base point uses one common linear boundary map
for all tested radii. Away from the visited sites no boundary data
or artificial trajectory are needed. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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
open Trajectory (Rules velocities direction)
open Trajectory.Chart (moveCost)
open Lifts (MatrixData)
variable {C b : ℝ} {r : Rules}

open Trajectory (activeStrip stateBox)

def BlockTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C : ℝ) (r : Rules) : Prop :=
  ∀ n : ℕ, activeStrip N n → ∀ w ∈ stateBox n,
    (∃ d ∈ velocities kinetic (moveCost r.K N r.δ), ∀ᶠ u in 𝓝[stateBox n] w,
      d ∈ (r.tests N n).good u ∧ ∀ L, ¬Site W φ m B J R N L n u) ∨
    (∃ a : Pivot C N, ∀ ρ : State, a.hit ρ → ∀ᶠ u in 𝓝[stateBox n] w,
      a.move ρ ∈ (r.tests N n).good u ∧
      ∀ {L A : ℝ} (g : Gauge W φ m B A), ⌊A⌋₊ = n → N ≤ A → A ≤ -u.1 →
        Site W φ m B J R N L n u → ∀ p : g.Shot (-β*L), a.Transfers ρ u p)

theorem block_decays (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R C : ℝ) :
    ∀ᶠ N in atTop, ∀ r : Rules, r.δ ≤ 1/400 → 184*(1+C)*64 ≤ r.K →
      BlockTests W φ m B J R N C r → Decays W φ m B J R N (4*(1+C)) r := by
  filter_upwards [Gauge.rooms W φ m B J R,eventually_ge_atTop C] with N hn hc
  intro r hr hk h n h₁ w h₂
  rcases h n h₁ w h₂ with ⟨d,hd,h₃⟩|⟨a,ha⟩
  · exact ⟨d,hd,h₃.mono fun _ hu => ⟨hu.1,fun {L} {_} _ _ _ _ hs => (hu.2 L hs).elim⟩⟩
  obtain ⟨ρ,he,_⟩ := a.solve
  refine ⟨a.move ρ,a.admissible ρ he hr hk,?_⟩
  filter_upwards [ha ρ he] with u hu
  refine ⟨hu.1,?_⟩
  intro L A g hi hg hw hs p
  exact a.terminal ρ he hc hg (hn g hi hg u hw hs) (hu.2 g hi hg hw hs p)

theorem block_measures (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J R : ℝ)
    (hu : β ≤ 1/100000000)
    (hc : OffBall.Clipping W φ (Gauge.crudePrice m + 2) (B/2))
    (hC : 0 ≤ C) :
    ∀ᶠ N in atTop, ∀ r : Rules, r.δ ≤ 1/400 → 184*(1+C)*64 ≤ r.K → r.c ≤ 1/16 →
      BlockTests W φ m B J R N C r → Measures W φ m B J R N r := by
  filter_upwards [block_decays W φ m B J R C,
    terminal_measures W φ m J R hu hc (by positivity : 0 ≤ 4*(1+C))] with N hn hm
  exact fun r hr hk ht h => hm r ht (hn r hr hk h)

end Critical.Shield.Method.Vary
