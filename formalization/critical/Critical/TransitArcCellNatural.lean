import Critical.TransitArcCellScale

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance firstCellNaturalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Critical.Trajectory.FirstContact.Outer.Residual
local notation "Op" => UnitTorusOperator

local notation "H₀" => UnitTorusL2
local notation "P₀" => Seed.product P
variable {D' ε H E : ℝ} {n : ℕ}


variable {f g : H₀} {x' : State} {d : ℝ} {a₁ a₂ : UnitTorus}


local notation "Z₀" => Tape 0


def cellMassSpeed (M N J σ : ℝ) (b : ℝ → State) (r : ℝ) : Prop :=
  |σ⁻¹*deriv (fun u => (b u).1) r*(Real.exp (-M))^2| < J/N^(1/50:ℝ)

theorem speed_rescale (hn : 0 < N) (hs : cellMassSpeed M N J σ b r) :
    MassMotion M N J (N^(12/25:ℝ)*σ) b r := by
  let d := N^(12/25:ℝ)
  have hd : 0 < d := by unfold d; positivity
  have he : Real.sqrt N = d*N^(1/50:ℝ) := by
    unfold d
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hn]
    norm_num
  have hx (x y : ℝ) : (d*σ)⁻¹*x*y = d⁻¹*(σ⁻¹*x*y) := by
    rw [mul_inv_rev]
    ring
  unfold MassMotion
  rw [hx,abs_mul,abs_inv,abs_of_pos hd,inv_mul_lt_iff₀ hd,he,← mul_div_assoc,
    mul_div_mul_left _ _ hd.ne']
  exact hs

theorem MarkWindow.normal {g : Gauge W φ m B M} (h : g.MarkWindow T N J)
    (hn : 1 ≤ N) (hσ : 0 < σ) (ha : ‖a‖ ≤ β/1024) (hL : ‖L‖ ≤ 1)
    (hf : g.Line b r l) (hr : r ∈ Ioo (0:ℝ) 1)
    (hc : ∀ t ∈ Icc (0:ℝ) 1, (b t).1 ∈ Ioo (low M T) (high M T) ∧ ‖kinetic (b t)‖ ≤ β/1024)
    (hd : HasDerivAt (fun u => kinetic (b u)) (σ • L) r)
    (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N) (hm : cellMassSpeed M N J σ b r)
    (hz : ∀ᵐ z ∂law₀, HasDerivAt (fun u => Meter.reaction (g.gridPhase 0 (b u))
        (g.grid.t 0) a z) (pulse₀ z) r) :
    firstSpread law₀ (g.firstMark a L b σ r) (N^(49/100:ℝ)) N := by
  let d := N^(12/25:ℝ)
  have hp := zero_lt_one.trans_le hn
  have hh : 1 ≤ d := Real.one_le_rpow hn (by norm_num)
  have hpos := zero_lt_one.trans_le hh
  have h₁ : ‖d⁻¹ • L‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg L) (inv_le_one_of_one_le₀ hh)).trans hL
  have h₂ : (d*σ) • d⁻¹ • L = σ • L := by
    rw [smul_smul,mul_comm d σ,mul_assoc,mul_inv_cancel₀ hpos.ne',mul_one]
  have h₃ : |(d*σ)⁻¹*l| ≤ 800/Real.sqrt N := by
    rw [mul_inv_rev,mul_comm σ⁻¹, mul_assoc,abs_mul,abs_inv,abs_of_pos hpos]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hh)).trans hl
  have ht := h (mul_pos hpos hσ) ha h₁ hf hr hc (by rw [h₂]; exact hd)
    h₃ (speed_rescale hp hm) hz
  have he : d*N^(1/100:ℝ) = N^(49/100:ℝ) := by
    unfold d
    rw [← Real.rpow_add hp]
    norm_num
  rw [← he]
  exact ht.rescale (g.firstMark_scale (ha.trans_lt (by linarith only [q.short])) L hpos b σ r)

end Gauge
end Critical.Shield.Method.Vary
