import Critical.SpatialRestartOrbitTerminalTail


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitTerminalLateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
set_option maxRecDepth 2000


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)

open Tangent.Origin TwoLoop.Physical

namespace Gauge




open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical
open Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
variable {θ ρ c D₀ χ : ℝ} {i : ℕ}

namespace FlatBoard
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {x : State} {h : s.Room (-A,x,0)} (b : FlatBoard h θ D₀)
open Shot.Thermal Room Even Board Alarm.OffBall Alarm.OffBall.Source
local notation "rad" => (fun k => Real.exp (b.grid.atTime k))
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)

theorem turn_far (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (hf : Family m)
    {ζ₀ : Spatial.Deep.Depth} (hc : Clipping W φ (64*ζ₀.val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (g : Green.Scheme β heatCost) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ χ > (0:ℝ), ∀ D : ℕ, ∀ᶠ A in atTop,
      ∀ {s : Gauge W φ m B A} {x : State} {h : s.Room (-A,x,0)}
        {θ D₀ : ℝ} (b : FlatBoard h θ D₀) {i : ℕ},
        Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
        i < b.grid.part.count → 1 ≤ θ*Real.log A → θ ≤ 1/50000 →
        ∀ {ρ u c : ℝ}, 256*(c+2)+1 ≤ u → 256*(c+2)+1 ≤ 8*ζ₀.val →
        h.RawCells (s.grid.firstFace (-β*A)) χ u →
        ρ ≤ Real.exp (b.grid.atTime i)/A^13 →
        A^28*s.startTime ≤ (Real.exp (b.grid.atTime i))^2 →
        ∀ {X : Tangent.Match.Velocity MatrixData} {H : ℝ}, 0 ≤ H → b.TurnPieces i X ρ H c D →
        (∀ p : UnitTorus × UnitTorus, Capped ((ν₀).restrict (h.safe (s.grid.firstFace
          (b.grid.atTime (i+1))))) 128 (b.turnReport i X p) (A^(1/100:ℝ)*H)) →
        b.TurnPrices i X H g.κ := by
  filter_upwards [turn_late W φ m hb hf hc hT hh hδ hu g] with R hR
  filter_upwards [hR] with J hJ
  intro χ hχ D
  filter_upwards [hJ χ hχ D,turn_localized W φ m B hχ D,eventually_ge_atTop (bufferPrice m φ B),
    eventually_ge_atTop (2/χ)] with A ht hs hbuf hn
  intro s x h θ D₀ b i hx hv hi hl ht' ρ u c hu' hζ hcell hρ hτ X H hH hp he
  let j := s.grid.firstFace (b.grid.atTime (i+1))
  have hk := (b.front_end hi hl).2
  obtain ⟨hb₀,hτ'⟩ := late_buffer s ((Nat.zero_le _).trans_lt hk) hbuf
    (Real.exp_pos (b.grid.atTime i)) hτ
  have hχ' : 2 ≤ χ*A := (div_le_iff₀' hχ).mp hn
  have hj : j ≤ s.grid.firstFace (-β*A) := by
    have hh := b.terminal_levels (show i+1 ≤ b.grid.part.count from hi)
    change j ≤ s.grid.firstFace (b.grid.atTime b.grid.part.count) at hh
    rwa [b.grid.last] at hh
  have hcell' : h.RawCells j χ u := fun l hl => hcell l (hl.trans_le hj)
  have hc' : h.RawCells (s.grid.firstFace (b.grid.atTime i)) χ u :=
    fun l hl => hcell' l (hl.trans_le (b.terminal_levels (Nat.le_succ i)))
  have ht₀ := ht b hx hv hi hl ht' hu' hζ hc' hρ hτ
  refine hs b (b.front_ratio hi hl ht').2 hcell' hu' ?_ ht₀ hH hp he
  have hA : 1 ≤ A := by linarith only [s.large]
  have hw : max s.buffer ρ ≤ Real.exp (b.grid.atTime (i+1))/A^13 :=
    (max_le hb₀ hρ).trans (div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (b.grid.ordered (Nat.le_succ i))) (by positivity))
  intro l hl hh
  exact b.turn_lens (i+1) hχ' hw l hl (hh.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hA (by decide : (1:ℕ) ≤ 24)) (s.grid.pos _).le))

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end
