import Critical.TransitArcRawPair
import Critical.TransitArcMeanShift
import Critical.TransitArcPrefixTrack

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcMeanSpeedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000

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


open Meter.Trace.Growth



open scoped ContinuousMap


open Meter.Drop
variable {E X : ℝ} {g : Gauge W φ m B M}
variable {Z θ₁ : ℝ} {d : GridDrop.Rates β C Z θ₁}

variable {n : ℕ} {Y F : ℝ → Modes.Sample (ℕ → Ω)}


variable {Q : (ℕ → Ω) → UnitTorusOperator}

local notation "τ" => RealAxis.HeatSymbol.time

theorem ReplayWindow.old_time (h : g.ReplayWindow J d) (hy : -M ≤ y) :
    1/τ (-y) ≤ h.X := by
  have he : 1/τ (-y) ≤ Real.exp (2*M) := by
    rw [RealAxis.HeatSymbol.time,neg_neg,← Real.exp_nat_mul,one_div,
      ← Real.exp_neg,Real.exp_le_exp]
    norm_num
    linarith only [hy]
  exact he.trans ((le_self_pow₀ h.account.one (by decide : (6:ℕ) ≠ 0)).trans h.grow)

theorem ReplayWindow.terminal_speed (h : g.ReplayWindow J d) (p₀ : g.Shot y)
    (hy : -M ≤ y) (ht : τ (-y) ≤ 1)
    (hf : g.Line b r l) (hr : r ∈ Ioo (0:ℝ) 1) (hN : 1 ≤ N) (hj : 800 < J)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, ‖kinetic (b t)‖ ≤ β/1024)
    (ha : ‖a‖ ≤ β/2048) (hσ : 0 < σ) (hL : ‖L‖ ≤ 1)
    (hd : HasDerivAt (fun u => kinetic (b u)) (σ • L) r)
    (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N) (hm : cellMassSpeed M N J σ b r)
    (hp : ∀ᵐ z ∂law₀, HasDerivAt (fun u =>
      Meter.reaction (g.gridPhase (g.grid.firstFace y) (b u)) (τ (-y)) a z) (Q z) r) :
    ∀ᵐ z ∂law₀, ‖Meter.moved (g.gridPhase (g.grid.firstFace y) (b r))
      (τ (-y)) a Q (kinetic (b r)) z‖ ≤ σ*h.X^14 := by
  have he := Ioo_subset_Icc_self hr
  have hx := hs _ he
  have hi := hf.domain _ he
  have ha' : ‖a‖ ≤ β/1024 := ha.trans (by linarith only [q.beta])
  have hu : ∀ᶠ u in 𝓝 r, u ∈ Icc (0:ℝ) 1 := Icc_mem_nhds hr.1 hr.2
  obtain ⟨n,hn,h₀⟩ : ∃ n < g.grid.k, g.grid.firstFace y = n ∨ g.grid.firstFace y = n+1 := by
    have hh : 0 < g.grid.k := Tilt.grid_pos (g.start 0) g.grid
    have ht' := p₀.bound
    exact ⟨g.grid.firstFace y-1,by omega,by omega⟩
  have hv := fun t ht => (p₀.gap_prefix g (hf.domain t ht) (hs t ht) ha').origin
  have hw (t) (ht : t ∈ Icc (0:ℝ) 1) :
      Meter.Secure (g.gridPhase (g.grid.firstFace y) (b t)) (g.grid.t (n+1)) a
        (g.grid.t (n+1)/(β/2)) := by
    rcases h₀ with h₀|h₀
    · rw [h₀]
      exact (g.gap_at_right hn (hf.domain _ ht) (hs _ ht) ha').origin
    rw [h₀]
    exact (g.gap_gridPhase hn (hf.domain _ ht) (hs _ ht) ha').origin
  have hp' := hp.mono fun z hz => Meter.Drop.transfer (hu.mono hv) (hu.mono hw) hz
  have hh := h.raw_speed_bound hn h₀ hf hr hN hj hs ha hσ hL hd hl hm hp'
  have hb : τ (-y)/(β/2) ≤ h.X :=
    (div_le_div_of_nonneg_right ht (half_pos q.beta).le).trans
      ((one_div_le_one_div_of_le (by have := q.beta; positivity)
        (half_le_self (half_pos q.beta).le)).trans h.gap)
  filter_upwards [hh] with z hz
  refine (hw _ he).fold_norm (p₀.gap_prefix g hi hx hx).origin h.large (h.time hn)
    (h.old_time hy) hb z (hz.trans ?_)
  rw [mul_assoc]
  exact mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (g.grid.unit _ hn)))

end Gauge
end Critical.Shield.Method.Vary
