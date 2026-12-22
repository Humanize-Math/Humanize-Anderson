import Critical.TransitArcReplayRange

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcReplayLiftInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem ReplayWindow.lift (h : g.ReplayWindow J d) {n : ℕ} (hn : n < g.grid.k)
    (hf : g.Line b r l) (hr : r ∈ Ioo (0:ℝ) 1) (hN : 1 ≤ N) (hj : 800 < J)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, ‖kinetic (b t)‖ ≤ β/1024)
    (ha : ‖a‖ ≤ β/2048) (hσ : 0 < σ) (hL : ‖L‖ ≤ 1)
    (hd : HasDerivAt (fun u => kinetic (b u)) (σ • L) r)
    (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N) (hm : cellMassSpeed M N J σ b r) :
    g.ShiftTape n hn d (fun u => g.gridPhase n (b u)) (fun u => g.gridPhase (n+1) (b u))
      r a L σ := by
  have he := Ioo_subset_Icc_self hr
  have hx := hs r he
  have h₀ := g.room_end (hf.domain _ he) hx
  obtain ⟨hp,hR⟩ := h₀.desk_geometry h.geometric h.scale hn
  have hX : 0 < h.X := lt_of_lt_of_le (by norm_num) h.large
  have hh : ∀ᶠ u in 𝓝 r, u ∈ Icc (0:ℝ) 1 := Icc_mem_nhds hr.1 hr.2
  have hπ := h.scale.pi _ (g.grid.last _ hn)
  have he' : ∀ᶠ u in 𝓝[>] (0:ℝ), u ≤ 1/h.X^3 :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by positivity))
  unfold ShiftTape
  dsimp only
  filter_upwards [self_mem_nhdsWithin,he',(shiftBy_tendsto r σ).eventually hh,
    hf.replay_dist hN hj h.total rfl hσ hL hd hl hm] with u hu hu' hmem hv
  have hu₀ : 0 < u := hu
  have hx' := hs _ hmem
  have h₁ := g.room_end (hf.domain _ hmem) hx'
  have hu₁ : ‖a+u • L‖ ≤ β/1024 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg hu₀.le]
    linarith only [ha,hu'.trans h.step,mul_le_of_le_one_right hu₀.le hL]
  have h₂ := h₀.begin_step (n:=n) h₁ h.account h.formula h.large h.gate hu₀ hu' hv.1
  obtain ⟨h₃,h₄⟩ := h₀.desk_bounds h₁ hn hx hx' ha hL h.step h.gap h.potential hπ h₂ hv.2
    (h.time hn) h.scale.floor (Z:=Z) (by linarith only [hR]) h.estimate h.bound h.price h.small
  refine ⟨h₀.data.i,?_⟩
  exact h₀.desk_lifts h₁ hn hx (ha.trans (by linarith only [q.beta])) hx' hu₁
    rfl rfl rfl rfl hp h₃ h₄

end Gauge
end Critical.Shield.Method.Vary
