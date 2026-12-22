import Critical.FastWaveInitial

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fastWaveStartInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def ScatterCost (μ : Measure Ω) (T : Ω → ℝ) (A B : ℝ) : Prop :=
  ∃ c : ℝ, Integrable (fun z => (T z-c)^2) μ ∧ 2*(∫ z, (T z-c)^2 ∂μ) + 2*A ≤ B^2

theorem ScatterCost.variance_bound {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y T : Ω → ℝ} (h : ScatterCost μ T A R)
    (hx : MemLp X 2 μ) (hy : Integrable (fun z => Y z^2) μ) (hh : (∫ z, Y z^2 ∂μ) ≤ A)
    (u : ℝ) (he : ∀ᵐ z ∂μ, X z = T z + Y z - u) :
    variance X μ ≤ R^2 := by
  obtain ⟨c,hc,hb⟩ := h
  have hi := (hx.sub (memLp_const (c-u))).integrable_sq
  refine (Meter.variance_from_square hx (c-u)).trans ?_
  have hd : (∫ z, (X z-(c-u))^2 ∂μ) ≤ ∫ z, 2*(T z-c)^2+2*Y z^2 ∂μ := by
    refine integral_mono_ae hi ((hc.const_mul _).add (hy.const_mul _)) ?_
    filter_upwards [he] with z hz

    rw [hz]
    linarith only [sq_nonneg (T z-c-Y z)]
  rw [integral_add (hc.const_mul _) (hy.const_mul _),integral_const_mul,
    integral_const_mul] at hd
  linarith only [hd,hh,hb]

structure StartTests (s : Gauge W φ m B N) (b : ℝ → State)
    (a L : Coordinates.Kinetic) (σ r l A R : ℝ) : Prop where
  positive : 0 < A
  small : 0 < R
  strength : |(b r).2.1| ≤ A
  slope : |σ⁻¹*l| ≤ A
  square : ScatterCost law₀ (s.firstSquare a (b r))
    (Alarm.Mass.price (capLimit B N) (b r).2.1 N) R
  mark : ScatterCost law₀ (s.firstMark a L b σ r)
    (Alarm.Mass.price (|σ⁻¹| * (thresholdSlope N B*|l|)) (σ⁻¹*l) N) R

variable {s} in
theorem StartTests.gap (h : s.StartTests b a L σ r l A R)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, Inside N (b t))
    (hl : ∃ K : ℝ≥0, LipschitzOnWith K (fun t => (b t).2.1) (Icc 0 1))
    (hr : r ∈ Ioo (0:ℝ) 1) (h₀ : HasDerivAt (fun t => (b t).2.1) l r)
    (he : ∀ᶠ u in 𝓝 r, Meter.Frame (s.gridPhase 0 (b u)) (kinetic (b u)) ∧
      Meter.Secure (s.gridPhase 0 (b u)) (s.grid.t 0) a Hs)
    (hc : DifferentiableAt ℝ (fun u => (b u).1) r)
    (hd : ∀ᵐ z ∂law₀, HasDerivAt (fun u => s.clamp (b u) z) (s.clampMark b r z) r)
    (hp : Meter.Mark pulse₀)
    (hz : ∀ᵐ z ∂law₀, HasDerivAt (fun u => Meter.reaction (s.gridPhase 0 (b u))
      (s.grid.t 0) a z) (pulse₀ z) r) :
    let d := s.gridPhase 0 (b r)
    let g := (b r).2.1
    |Meter.primary law₀ d (s.grid.t 0) a - g^2| +
      |Meter.velocity law₀ d (s.grid.t 0) a L pulse₀ σ - 2*g*(σ⁻¹*l)| ≤
      6*A*R+3*R^2 := by
  have h₁ := hb r (Ioo_subset_Icc_self hr)
  have hy := he.self_of_nhds
  obtain ⟨hx,hv⟩ := Meter.Noise.standard (Seed.copy W 0)
  refine hy.2.bare_cost hp hx hv h.positive h.small h.strength h.slope ?_ ?_
  · obtain ⟨hi,hj⟩ := s.clamp_square h₁
    refine h.square.variance_bound
      ((hy.2.ordinary_mem 0).sub (hx.const_mul _)) hi hj ((b r).1-1) ?_
    filter_upwards with z

    rw [s.first_expansion h₁ hy.1 hy.2 z,clampError]
    ring
  obtain ⟨hi,hj⟩ := s.clamp_square_mark hb hl hr h₀ σ⁻¹
  refine h.mark.variance_bound
    ((hy.2.observed_mem L hp σ).sub (hx.const_mul _)) hi hj
    (σ⁻¹ * deriv (fun u => (b u).1) r) ?_
  filter_upwards [hd,hz] with z h₂ h₃
  have h₄ : ∀ᶠ u in 𝓝 r, Inside N (b u) :=
    (show ∀ᶠ u in 𝓝 r, u ∈ Icc (0:ℝ) 1 from Icc_mem_nhds hr.1 hr.2).mono hb

  rw [s.mark_expansion z (h₄.and he) hc h₂ h₃]
  ring

end Gauge
end Critical.Shield.Method.Vary

