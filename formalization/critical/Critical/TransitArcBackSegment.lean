import Critical.TransitArcBackPiece
import Critical.TransitArcMassRegular

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcBackSegmentInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}
local notation "τ" => RealAxis.HeatSymbol.time


variable {d u₀ u₁ : ℝ}

theorem ShortTerminal.segments (h : v.ShortTerminal D₀ R T κ C)
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j)) (ht : 0 < T)
    (hc : ∃ H : ℝ≥0, LipschitzWith H c)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
      MeanPath.Interior (v.sample (curve j p z (t,c t))) P R 0)
    (hi : i < k) :
    v.TerminalPath (physicalLine j p z c k i) (C*(GridLine.part k*naturalSize j p z)) := by
  let F := Secant.weight (scale j) (firstChange j p z) (secondChange p z)
  let V := Real.exp (-(3*κ)*scale j)
  let D := GridLine.part k*F
  have hp : 0 < 1+|D| := by positivity
  have hv : 0 < V/(1+|D|) := div_pos (Real.exp_pos _) hp
  refine TerminalPath.pieces hv ?_
  intro a ha b hb hab hab'
  have he : |segmentAt k i b - segmentAt k i a| = |b-a| * GridLine.part k := by
    rw [segmentAt,segmentAt,← sub_mul,add_sub_add_left_eq_sub,abs_mul,
      abs_of_nonneg (by unfold GridLine.part; positivity : 0 ≤ GridLine.part k)]
  have he' : |segmentAt k i b - segmentAt k i a| * F ≤ V := by
    rw [he,mul_assoc,abs_of_pos (sub_pos.mpr hab)]
    refine le_trans (b:=(b-a)*(1+|D|)) ?_ ((lt_div_iff₀ hp).mp hab').le
    exact mul_le_mul_of_nonneg_left ((le_abs_self D).trans
      (le_add_of_nonneg_left zero_le_one)) (sub_pos.mpr hab).le
  have hw := h.piece_bound e w ht hc hd (segment_mem hi ha) (segment_mem hi hb) he'
  have h₀ (t : ℝ) : piece (segmentAt k i a) (segmentAt k i b) t = segmentAt k i (piece a b t) := by
    unfold piece segmentAt
    ring
  rw [he,show C*(|b-a| * GridLine.part k * naturalSize j p z) =
    |b-a| * (C*(GridLine.part k*naturalSize j p z)) by ring] at hw
  simp only [h₀] at hw
  exact hw

theorem ShortTerminal.priced (h : v.ShortTerminal D₀ R T κ C)
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j)) (ht : 0 < T)
    (hc : ∃ H : ℝ≥0, LipschitzWith H c)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
      MeanPath.Interior (v.sample (curve j p z (t,c t))) P R 0)
    (hi : i < k) (hn : 0 < N) (hl : N ≤ scale j) (hC : 0 ≤ C)
    (hC' : C ≤ Real.exp (β/2*scale j)) :
    v.TerminalPath (physicalLine j p z c k i)
      (Real.exp (β/2*scale j)*(Meter.arcWeight N j p z k/N)) := by
  filter_upwards [h.segments e w ht hc hd hi] with t hs ht' e₀ he
  have hh : 0 ≤ naturalSize j p z := by have := scale_pos j; unfold naturalSize; positivity
  exact (hs ht' e₀ he).mono (mul_le_mul hC' (naturalSize_part hn hl p z k)
    (mul_nonneg (by unfold GridLine.part; positivity) hh) (hC.trans hC'))

end Gauge
end Critical.Shield.Method.Vary
