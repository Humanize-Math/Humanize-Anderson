import Critical.TransitArcRawPrice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcRawPairInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem ReplayWindow.raw_pair (h : g.ReplayWindow J d) {n : ℕ} (hn : n < g.grid.k)
    (hc : 32*(historyExponent m+512) ≤ crudePrice m)
    (hfund : 512 ≤ shortFund β M)
    {S : Set (ℕ → Ω)} (hS : MeasurableSet S)
    (hμ : (law₀).real Sᶜ ≤ Real.exp (-(crudePrice m+2)*M))
    (hf : g.Line b r l) (hr : r ∈ Ioo (0:ℝ) 1) (hN : 1 ≤ N) (hj : 800 < J)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, ‖kinetic (b t)‖ ≤ β/1024)
    (ha : ‖a‖ ≤ β/2048) (hσ : 0 < σ) (hL : ‖L‖ ≤ 1)
    (hd : HasDerivAt (fun u => kinetic (b u)) (σ • L) r)
    (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N) (hm : cellMassSpeed M N J σ b r)
    (hp₀ : Meter.Mark Q) (hq₀ : Meter.Mark Q')
    (hp : ∀ᵐ z ∂law₀,
      HasDerivAt (fun u => Meter.reaction (g.gridPhase n (b u)) (g.grid.t n) a z) (Q z) r)
    (hq : ∀ᵐ z ∂law₀,
      HasDerivAt (fun u => Meter.reaction (g.gridPhase (n+1) (b u)) (g.grid.t (n+1)) a z) (Q' z) r)
    (hh : g.RawPairOn n (g.gridPhase n (b r)) a Q Q' σ S) :
    g.RawMoments n (g.gridPhase n (b r)) a Q Q' σ := by
  have he := Ioo_subset_Icc_self hr
  have hx := hs _ he
  have hi := hf.domain _ he
  have ha' : ‖a‖ ≤ β/1024 := ha.trans (by linarith only [q.beta])
  have hu : ∀ᶠ u in 𝓝 r, u ∈ Icc (0:ℝ) 1 := Icc_mem_nhds hr.1 hr.2
  have hv := fun t ht => (g.gap_gridPhase hn.le (hf.domain t ht) (hs t ht) ha').origin
  have hw := fun t ht => (g.gap_at_right hn (hf.domain t ht) (hs t ht) ha').origin
  have hp' := hp.mono fun z hz => Meter.Drop.transfer (hu.mono hv) (hu.mono hw) hz
  have hp₁ := (g.gap_gridPhase hn.le hi hx ha').origin.transport_mark
    (g.gap_at_right hn hi hx ha').origin hp₀
  have h₁ := h.raw_speed_bound hn (Or.inl rfl) hf hr hN hj hs ha hσ hL hd hl hm hp'
  have h₂ := h.raw_speed_bound hn (Or.inr rfl) hf hr hN hj hs ha hσ hL hd hl hm hq
  have hcost := h.raw_price_bound hc hμ
  unfold RawMoments
  rw [← raw_fund_sq]
  exact ⟨hh.1.full hS hp₁ h₁ hcost (raw_fund hfund),hh.2.full hS hq₀ h₂ hcost (raw_fund hfund)⟩

end Gauge
end Critical.Shield.Method.Vary
