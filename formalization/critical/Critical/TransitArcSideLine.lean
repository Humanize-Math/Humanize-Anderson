import Critical.TransitArcSideResult

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSideLineInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {Q Q' : (ℕ → Ω) → UnitTorusOperator}

def SideMoments (g : Gauge W φ m B M) (n : ℕ) (Y F : Modes.Sample (ℕ → Ω))
    (a L : Coordinates.Kinetic) (Q Q' : (ℕ → Ω) → UnitTorusOperator) (σ : ℝ) : Prop :=
  let t := g.grid.t (n+1)
  SideMoment (g.grid.tiles n) law₀ Y t a L (Meter.changeScreen Y (g.grid.t n) t a Q)
    σ (shiftMoment β M) ∧ SideMoment (g.grid.tiles n) law₀ F t a L Q' σ (shiftMoment β M)

theorem ReplayWindow.side_line (h : g.ReplayWindow J d) {n : ℕ} (hn : n < g.grid.k)
    (hrare : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, (law₀).real (g.labels (b t) n i) ≤ Real.exp (-β*M))
    (hf : g.Line b r l) (hr : r ∈ Ioo (0:ℝ) 1) (hN : 1 ≤ N) (hj : 800 < J)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, ‖kinetic (b t)‖ ≤ β/1024)
    (ha : ‖a‖ ≤ β/2048) (hσ : 0 < σ) (hL : ‖L‖ ≤ 1)
    (hd : HasDerivAt (fun u => kinetic (b u)) (σ • L) r)
    (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N) (hm : cellMassSpeed M N J σ b r)
    (hprice : ShiftPrice β C Z θ₁ M) (hb : SidePrice β M Z)
    (hc : (g.dropBudget d n hn).cost ≤ (GridDrop.jump β M)^2)
    (hp : ∀ᵐ z ∂law₀,
      HasDerivAt (fun u => Meter.reaction (g.gridPhase n (b u)) (g.grid.t n) a z) (Q z) r)
    (hq : ∀ᵐ z ∂law₀,
      HasDerivAt (fun u => Meter.reaction (g.gridPhase (n+1) (b u)) (g.grid.t (n+1)) a z) (Q' z) r)
    (hh : g.SideMoments n (g.gridPhase n (b r)) (g.gridPhase (n+1) (b r)) a L Q Q' σ) :
    Shifted (g.dropBudget d n hn) (g.grid.tiles n) law₀
      (fun u => g.gridPhase n (b u)) (fun u => g.gridPhase (n+1) (b u))
      r (g.grid.t (n+1)) a L σ (GridDrop.envelope β M) := by
  have hβ := q.beta
  have ha' : ‖a‖ ≤ β/1024 := ha.trans (by linarith only [hβ])
  have hu : ∀ᶠ u in 𝓝 r, u ∈ Icc (0:ℝ) 1 := Icc_mem_nhds hr.1 hr.2
  refine side_shifted (A:=g.grid.t n/(β/2)) (E:=g.grid.t (n+1)/(β/2))
    (h.side_tiles hn hrare hf hr hN hj hs ha hσ hL hd hl hm) hprice hb hc
    (ha.trans (by linarith only [q.short])) hL ?_ ?_ hp hq hh.1 hh.2
  · filter_upwards [hu] with u hu'
    have h₁ := hf.domain _ hu'
    have h₂ := hs _ hu'
    exact ⟨(g.gap_gridPhase hn.le h₁ h₂ ha').origin,(g.gap_at_right hn h₁ h₂ ha').origin,
      (g.gap_gridPhase hn h₁ h₂ ha').origin⟩
  filter_upwards [(shiftBy_tendsto r σ).eventually hu,
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (show 0 < β/2048 by positivity)),
    self_mem_nhdsWithin] with u h₀ h' h''
  have h₁ := hf.domain _ h₀
  have h₂ := hs _ h₀
  have hu' : 0 < u := h''
  have ha'' : ‖a+u • L‖ ≤ β/1024 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg hu'.le]
    exact (add_le_add ha (mul_le_of_le_one_right hu'.le hL)).trans (by linarith only [h'])
  exact ⟨(g.gap_at_right hn h₁ h₂ ha'').origin,(g.gap_gridPhase hn h₁ h₂ ha'').origin⟩

end Gauge
end Critical.Shield.Method.Vary
