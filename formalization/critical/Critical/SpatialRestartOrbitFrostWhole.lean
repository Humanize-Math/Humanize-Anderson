import Critical.SpatialRestartOrbitFrostReplay
import Critical.TransitArcLegTailScale
import Critical.TransitArcRawSpeed

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitFrostWholeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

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


open Trajectory.FirstContact.Outer.Residual

variable {Q : (ℕ → Ω) → UnitTorusOperator}

local notation "τ" => RealAxis.HeatSymbol.time

/-- All sample secants, including exceptional noise events, at the exact
time being tested. The screening symbol is kept constant in this chord. -/
theorem ReplayWindow.frost_chord (h : g.ReplayWindow J d) (p₀ : g.Shot y)
    (hy : -M ≤ y) (ht : radiusTime y ≤ 1) (hπ : 2*Real.pi*Real.sqrt (radiusTime y) ≤ 1)
    (hf : g.Line b r l) (hr : r ∈ Ioo (0:ℝ) 1) (hN : 1 ≤ N) (hj : 800 < J)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, ‖kinetic (b t)‖ ≤ β/1024)
    (ha : ‖a‖ ≤ β/1024) (hσ : 0 < σ) (hL : ‖L‖ ≤ 1)
    (hd : HasDerivAt (fun u => kinetic (b u)) (σ • L) r)
    (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N) (hm : cellMassSpeed M N J σ b r)
    {D' η : ℝ} (hb : Meter.ReplayRate (β/2) heatCost D' η) (hB : D' ≤ h.X) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ z : ℕ → Ω,
      let T := fun t => Meter.reaction (g.gridPhase (g.grid.firstFace y) (b t)) (radiusTime y) a z
      let V := u⁻¹ • (T (shiftBy r σ u) - T r)
      ‖V‖ ≤ Real.sqrt (radiusTime y)^6*h.X^8 ∧
        Rapid V (Real.sqrt (radiusTime y)) (h.X^8) (η/2) := by
  have he := Ioo_subset_Icc_self hr
  have hx := hs r he
  have h₀ := g.room_end (hf.domain _ he) hx
  have hX : 0 < h.X := lt_of_lt_of_le (by norm_num) h.large
  have hh : ∀ᶠ u in 𝓝 r, u ∈ Icc (0:ℝ) 1 := Icc_mem_nhds hr.1 hr.2
  have he' : ∀ᶠ u in 𝓝[>] (0:ℝ), u ≤ 1/h.X^3 :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by positivity))
  obtain ⟨n,hn,h₀'⟩ : ∃ n < g.grid.k, (g.grid.firstFace y = n ∧ g.grid.firstFace y = 0)
      ∨ g.grid.firstFace y = n+1 := by
    have hh : 0 < g.grid.k := Tilt.grid_pos (g.start 0) g.grid
    have ht' := p₀.bound
    exact ⟨g.grid.firstFace y-1,by omega,by omega⟩
  have ht' : 0 < radiusTime y := by unfold radiusTime; positivity
  have hi : 1/radiusTime y ≤ h.X := by
    have hb' := h.old_time hy
    rw [RealAxis.HeatSymbol.time,neg_neg] at hb'
    exact hb'
  have hu₀ : 1024 ≤ h.X := by
    refine le_trans ?_ h.grow
    have he : 4 ≤ Real.exp (2*M) := by
      rw [two_mul,Real.exp_add]
      have hN : 2 ≤ Real.exp M := by linarith only [g.large,Real.add_one_le_exp M]
      exact (le_of_eq (by norm_num : (4:ℝ) = 2*2)).trans
        (mul_le_mul hN hN (by norm_num) (Real.exp_pos _).le)
    exact le_trans (by norm_num : (1024:ℝ) ≤ 4^6) (pow_le_pow_left₀ (by norm_num) he 6)
  filter_upwards [self_mem_nhdsWithin,he',(shiftBy_tendsto r σ).eventually hh,
    hf.replay_dist hN hj h.total rfl hσ hL hd hl hm] with u hu hu' hmem hv
  have hx' := hs _ hmem
  have h₁ := g.room_end (hf.domain _ hmem) hx'
  have h₂ := h₀.begin_step (n:=n) h₁ h.account h.formula h.large h.gate hu hu' hv.1
  have hh := h₀.desk_frost_pair h₁ hn h₀' p₀ rfl (hf.domain _ he) (hf.domain _ hmem)
    hx hx' ha h.gap h.potential (Real.sqrt_le_one.mpr ht) hπ h₂ hv.2
  intro z T V
  refine ⟨hh.raw_bound hu₀ (Real.sq_sqrt ht'.le) hi _,?_⟩
  intro x f he R
  have hh' := hh.quotient_rapid hb z he R
  rw [Meter.replayQuotient,smul_zero,add_zero,Complex.coe_smul] at hh'
  exact hh'.trans (by have := Meter.replay_fee_le h.large hB; gcongr)

end Gauge
end Critical.Shield.Method.Vary

