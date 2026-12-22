import Critical.TransitArcRawPath

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcRawSpeedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem raw_speed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {U : E} (hs : 0 < σ) (hp : HasDerivAt f U r)
    (hh : ∀ᶠ u in 𝓝[>] (0:ℝ), ‖u⁻¹ • (f (shiftBy r σ u) - f r)‖ ≤ A) :
    ‖U‖ ≤ A*σ := by
  have hc : HasDerivAt (shiftBy r σ) σ⁻¹ 0 := by
    simpa only [shiftBy,one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const σ⁻¹).const_add r)
  have he : HasDerivAt (fun h => f (shiftBy r σ h)) (σ⁻¹ • U) 0 :=
    (show HasDerivAt f U (shiftBy r σ 0) by simpa [shiftBy] using hp).scomp _ hc
  have ht := ((hasDerivAt_iff_tendsto_slope.mp he).mono_left (nhdsGT_le_nhdsNE 0)).norm
  have h₀ : ‖σ⁻¹ • U‖ ≤ A := by
    refine le_of_tendsto ht ?_
    filter_upwards [hh] with u hu
    simpa only [slope_def_module,sub_zero,shiftBy,zero_mul,add_zero] using hu
  rwa [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hs,inv_mul_le_iff₀ hs,mul_comm σ] at h₀

variable {Q : (ℕ → Ω) → UnitTorusOperator}

theorem ReplayWindow.raw_speed_bound (h : g.ReplayWindow J d) {n : ℕ} (hn : n < g.grid.k)
    {j : ℕ} (hj' : j = n ∨ j = n+1)
    (hf : g.Line b r l) (hr : r ∈ Ioo (0:ℝ) 1) (hN : 1 ≤ N) (hj : 800 < J)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, ‖kinetic (b t)‖ ≤ β/1024)
    (ha : ‖a‖ ≤ β/2048) (hσ : 0 < σ) (hL : ‖L‖ ≤ 1)
    (hd : HasDerivAt (fun u => kinetic (b u)) (σ • L) r)
    (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N) (hm : cellMassSpeed M N J σ b r)
    (hp : ∀ᵐ z ∂law₀, HasDerivAt
      (fun u => Meter.reaction (g.gridPhase j (b u)) (g.grid.t (n+1)) a z) (Q z) r) :
    ∀ᵐ z ∂law₀, ‖Q z‖ ≤ (Real.sqrt (g.grid.t (n+1)))^6*σ*h.X^8 := by
  have he := Ioo_subset_Icc_self hr
  have hx := hs r he
  have h₀ := g.room_end (hf.domain _ he) hx
  have hX : 0 < h.X := lt_of_lt_of_le (by norm_num) h.large
  have hh : ∀ᶠ u in 𝓝 r, u ∈ Icc (0:ℝ) 1 := Icc_mem_nhds hr.1 hr.2
  have he' : ∀ᶠ u in 𝓝[>] (0:ℝ), u ≤ 1/h.X^3 :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by positivity))
  filter_upwards [hp] with z hz
  rw [mul_right_comm]
  apply raw_speed hσ hz
  filter_upwards [self_mem_nhdsWithin,he',(shiftBy_tendsto r σ).eventually hh,
    hf.replay_dist hN hj h.total rfl hσ hL hd hl hm] with u hu hu' hmem hv
  have hx' := hs _ hmem
  have h₁ := g.room_end (hf.domain _ hmem) hx'
  have h₂ := h₀.begin_step (n:=n) h₁ h.account h.formula h.large h.gate hu hu' hv.1
  exact h₀.desk_raw h₁ h hn hj' hx hx' ha h₂ hv.2 z

end Gauge
end Critical.Shield.Method.Vary
