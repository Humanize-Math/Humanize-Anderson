import Critical.FastWaveLine

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fastWaveInputInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {D₁ ε H : ℝ}

/-- All random terms in this initial price are quadratic responses.  The
constant mode before clipping has variance one and the clipping price is
included by the two Gaussian tail estimates. -/
structure Preamble (v : Gauge W φ m B (scale j)) (p z : Record.Box) (c : ℝ → ℝ)
    (k i : ℕ) (r N D ε H : ℝ) : Prop where
  prices : ∃ A R : ℝ, v.StartTests (physicalLine j p z c k i)
    (anchor p z k i) (normalizedDirection N j p z k)
    (Meter.arcWeight N j p z k / N) r (lineSlope j p z k i r) A R ∧
    N*(6*A*R+3*R^2) ≤ ε ∧ 2*N*A^2+ε ≤ H
  one : 1 ≤ H
  small : ((scale j)^4)⁻¹ ≤ ε
  original : Meter.bare N j p z k i r ∈ Meter.box D
  initial : (N * Meter.primary law₀ (v.samplesAt 0 p z c k i r)
    (v.grid.t 0) (anchor p z k i),anchor p z k i) ∈ Meter.box D

theorem Preamble.close (h : v.Preamble p z c k i r N D₁ ε H)
    (hn : 0 < N) (hw : 0 < Meter.arcWeight N j p z k) (hr : r ∈ Ioo (0:ℝ) 1)
    (hm : ‖matrix p z (segmentAt k i r) - anchor p z k i‖ ≤ ((scale j)^4)⁻¹)
    (hf : v.Line (physicalLine j p z c k i) r (lineSlope j p z k i r))
    (he : ∀ᶠ u in 𝓝 r,
      Meter.Frame (v.samplesAt 0 p z c k i u) (trajectory p z k i u) ∧
      Meter.Safe (v.samplesAt 0 p z c k i u) (v.grid.t 0) (anchor p z k i) M)
    (hp : Meter.Mark pulse₀)
    (hz : ∀ᵐ y ∂law₀, HasDerivAt (fun u => Meter.reaction (v.samplesAt 0 p z c k i u)
      (v.grid.t 0) (anchor p z k i) y) (pulse₀ y) r) :
    let a := anchor p z k i
    let d := v.samplesAt 0 p z c k i r
    let Z := Meter.arcWeight N j p z k
    let L := normalizedDirection N j p z k
    Meter.Close (Meter.bare N j p z k i r) (deriv (Meter.bare N j p z k i) r) a L
      (Meter.primary law₀ d (v.grid.t 0) a)
      (Meter.velocity law₀ d (v.grid.t 0) a L pulse₀ (Z/N)) Z N D₁ ε H := by
  obtain ⟨A,R,ht,h₁,h₂⟩ := h.prices
  have hc := ht.gap (Hs := M) hf.domain hf.lip hr hf.smooth
    (he.mono (fun _ hu => ⟨hu.1,hu.2.origin⟩)) hf.mass hf.clamp hp hz
  have hg := ((hf.smooth.pow 2).const_mul N).prodMk (trajectory_deriv hn hw i r)
  refine Meter.bare_close hn hw hc h₁ ?_ ?_ ?_
    ((normalizedDirection_bound hn j p z k).trans h.one) (hm.trans h.small) h.original h.initial
  · rw [show deriv (Meter.bare N j p z k i) r = _ from hg.deriv]
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,
      show (physicalLine j p z c k i r).2.1 = couplingAt j p z (segmentAt k i r) from rfl]
    field_simp
    ring
  · rw [show deriv (Meter.bare N j p z k i) r = _ from hg.deriv]
  rw [abs_mul,abs_of_pos hn,abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<2 from by norm_num)]
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left ht.strength (by norm_num : (0:ℝ) ≤ 2)) ht.slope
      (abs_nonneg _) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht.positive.le)) hn.le) ε) ?_
  linarith only [h₂]

end Gauge
end Critical.Shield.Method.Vary

