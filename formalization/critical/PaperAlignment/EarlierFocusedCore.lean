import PaperAlignment.EarlierFocusedEnergy
import PaperAlignment.EarlierFocusedRestart
import PaperAlignment.EarlierFocusedBill

/-! Charges for actual probe readings at any given old boundary before the insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedCoreInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
open RealAxis.HeatSymbol
open Board Tangent Tangent.Even Tangent.Even.Pieces Shot.Thermal
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "U₀" => UnitTorusL2
variable {i : ℕ} {u : ℝ} {x : UnitTorus} {z z' : ℕ → Ω}
variable {L κ γ R α : ℝ} {f : U₀}

def EarlierFocusedPrice (hj : j < s.grid.k) (hi : i ≤ s.grid.k)
    (hu : u ∈ s.grid.arc i) (x : UnitTorus) (f : U₀)
    (z z' : ℕ → Ω) (L κ γ δ : ℝ) :=
  let b := h.contact hi hu
  let r := Real.sqrt (τ)
  let pair := h.earlierFocusedOld hj hi hu
  let φ := pulsePrice (τ) b.S (L*A^2) A κ
  let ψ := pulseLoss (τ) b.S (L*A^2) A γ
  ∀ {σ : ℝ}, 0 < σ →
    let W (T : Op) := tapered (ν₂) (earlierPairFee (x,x) r κ)
      (fun z => ‖Reading.report b.positive T z‖ / σ)
    (∀ T : Op, ‖pair z f T‖ ≤ σ*(φ*W T) + ψ*(b.S*‖T‖)) ∧
    (∀ T : Op, ‖pair z' f T‖ ≤ σ*(φ*W T) + ψ*(b.S*‖T‖)) ∧
    (∀ T T' : Op, ‖pair z f T - pair z' f T'‖ ≤
      2*(σ*(φ*(W T*δ))+ψ*(b.S*‖T‖)) + (σ*(φ*W (T-T')) + ψ*(b.S*‖T-T'‖)))

theorem earlier_focused_core (hj : j < s.grid.k) (hi : i ≤ s.grid.k) (hu : u ∈ s.grid.arc i)
    {δ : ℝ} (hL : 0 < L) (hk : 0 < κ) (hg : 0 < γ) (hd : 0 < δ)
    (hd' : δ ≤ 1) (ht : (τ) ≤ 1) :
    let b := h.contact hi hu
    let r := Real.sqrt (τ)
    let D := L*A^3/(b.S/(τ))^2
    let E := Real.exp (-(γ*A^2))
    let g (z : ℕ → Ω) := h.earlierFocusedReturn hj hi hu z f
    ShellBill (warm_pos b.positive) x r κ D (D*E) (g z) →
    ShellBill (warm_pos b.positive) x r κ D (D*E) (g z') →
    ShellBill (warm_pos b.positive) x r κ (D*δ) (D*E) (g z-g z') →
    h.EarlierFocusedPrice hj hi hu x f z z' L κ γ δ := by
  intro b r D E g hf hf' hff' σ hσ W
  have ht₀ := s.grid.pos (j+1)
  have hr : 0 < r := Real.sqrt_pos.mpr ht₀
  have hr' : r ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using ht⟩
  have h₁ := ShellBill.focus_base ht₀ b.positive hf
  have h₂ := ShellBill.focus_base ht₀ b.positive hf'
  have h₃ := ShellBill.focus_norm ht₀ b.positive hff'
  rw [smul_sub] at h₃
  have h₄ := earlier_focused_energy (b:=b) ht₀ hr hr' hk hg h₁
  have h₅ := earlier_focused_energy (b:=b) ht₀ hr hr' hk hg h₂
  refine ⟨fun T => h₄ T hσ,fun T => h₅ T hσ,?_⟩
  intro T T'
  have h₆ := earlier_focused_energy_change (b:=b) ht₀ hr hr' hk hg hL s.pos hd hd'
    h₁ h₂ h₃ T hσ
  let pair := h.earlierFocusedOld hj hi hu
  change ‖pair z f T - pair z' f T'‖ ≤ _
  rw [show pair z f T - pair z' f T' = pair z f T - pair z' f T + pair z' f (T-T') by
    unfold pair earlierFocusedOld
    dsimp only
    rw [ContinuousLinearMap.sub_apply,inner_sub_right,mul_sub];abel]
  exact (norm_add_le _ _).trans (add_le_add h₆ (h₅ (T-T') hσ))

end Room
end Gauge
end Critical.Shield.Method.Vary