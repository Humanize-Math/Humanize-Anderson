import PaperAlignment.CommonSegmentOrbit

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSegmentTerminalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance commonSegmentTerminalSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance commonSegmentTerminalBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Channel
open scoped ScoreNoise

open Tangent.Cylindrical.Local


open LinearFlow.Meter Shield.Alarm.OffBall
attribute [local instance] dual


variable [StandardBorelSpace Ω]
  {Γ I : Type} [MeasurableSpace Γ] {x : State}
  {α β₀ : ℝ} {a L₀ a₀ : Coordinates.Kinetic} {t ξ σ κ C D₀ : ℝ} {Y : (ℕ → Ω) → Operator}
  {p : Seed.Cover (Real.sqrt t)} {hr : 0 < t/512}


open LinearFlow.Meter.Trace.Growth
local notation "τ" => RealAxis.HeatSymbol.time


open Coordinates


variable {δ : ℝ}



theorem segment_terminal (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hξ : 0 < ξ) :
    ∀ᶠ N : ℝ in atTop, ∀ {A y α β₀ C σ δ : ℝ} {s : Gauge W φ m B A} {x : State}
    {a m₀ L₀ : Coordinates.Kinetic} {Y : (ℕ → Ω) → Operator}
    (h : OrbitBundle s (s.grid.firstFace y) x (τ (-y)) a Y N ξ σ C α)
    (_ : s.Shot y) (_ : ‖kinetic x‖ ≤ 1/32)
    (_ : Secure (s.gridPhase (s.grid.firstFace y) x) (τ (-y)) (kinetic x) (τ (-y)/(β/2)))
    (_ : LinearFlow.Meter.SegmentSafe (s.gridPhase (s.grid.firstFace y) x) (τ (-y)) a m₀ (τ (-y)/(β/2)))
    (_ : ‖a‖ ≤ 1/32) (_ : ‖m₀‖ ≤ 1/32)
    (_ : τ (-y) ≤ 1) (_ : 2*Real.pi*Real.sqrt (τ (-y)) ≤ 1)
    (_ : N ≤ A) (_ : 0 < σ)
    (_ : MeanWindow (β/2) heatCost ξ δ C α N) (_ : KernelReader W Y)
    (_ : ReferenceWindow (β/2) heatCost β₀ N) (_ : α ≤ β₀) (_ : 1 ≤ C)
    (_ : MotionReady W φ m B ξ C α N)
    (_ : -A ≤ y) (_ : y < -β*A)
    (_ : ∀ hv : ‖kinetic x‖ ≤ 1/8,
      SingleColumn W h.ht (centeredColumn (s.gridPhase (s.grid.firstFace y) x) (τ (-y)) (kinetic x) hv)
      (Real.sqrt (τ (-y))) (τ (-y)*(Real.sqrt N)⁻¹) N ξ C α)
    (_ : ‖kinetic x-a‖ ≤ (A^4)⁻¹) (_ : Mark Y),
    let U₀ := s.gridPhase (s.grid.firstFace y) x
    2048*‖kinetic x-a‖ ≤ N^(-(2*δ)) ∧
    (∀ i j, |LinearFlow.Meter.cosine (LinearFlow.Meter.mean ν₀
      (LinearFlow.Meter.residual U₀ (τ (-y)) (kinetic x) a)) i j| ≤ N^(-(2*δ))/4) ∧
    (∀ i j, |LinearFlow.Meter.cosine (LinearFlow.Meter.mean ν₀
      (ordinary U₀ (τ (-y)) a)) i j| ≤ N^(-(2*δ))/2) ∧
    SegmentBandBounds ν₀ U₀ (τ (-y)) a m₀ Y N (max (N^ξ) (lowPrice β)) (N^(2*ξ)*σ) ∧
    EndLegs (Seed.product P) U₀ (τ (-y)) a L₀ N (Real.sqrt (N^ξ)) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),segment_bands q.beta hξ] with N he hband
  intro A y α β₀ C σ δ s x a m₀ L₀ Y h g hx href₀ ha ha₀ hm₀ ht hπ hn hs e q₀ href hk hc
    w hl hy hcol hnear hp U₀
  obtain ⟨hmn,⟨k⟩⟩ := h.segment_kernels (L₀ := L₀) g hx href₀ ha ha₀ hm₀ ht hπ hn hs.le
    e q₀ href hk hc w hl hy hcol
  have hN := zero_lt_one.trans_le he
  have hsmall : ‖kinetic x-a‖ ≤ N^ξ*(Real.sqrt N)⁻¹ := by
    have hh := hnear.trans (inv_anti₀ (pow_pos hN 4) (pow_le_pow_left₀ hN.le hn 4))
    have hd : (N^4)⁻¹ = N^((-4):ℝ) := by
      rw [Real.rpow_neg hN.le,← Real.rpow_natCast N 4]
      norm_num
    rw [Real.sqrt_eq_rpow,← div_eq_mul_inv,← Real.rpow_sub hN]
    exact hh.trans (hd.trans_le (Real.rpow_le_rpow_of_exponent_le he (by linarith only [hξ])))
  have hcost := e.2.1 hn (norm_nonneg _) hnear
  have hkin : 2048*‖kinetic x-a‖ ≤ N^(-(2*δ)) := by
    linarith only [hcost,hsmall,norm_nonneg (kinetic x-a),sq_nonneg ‖kinetic x-a‖]
  refine ⟨hkin,fun i j => (hmn i j).trans hcost,?_,?_,k.terminal ha ht hN⟩
  · intro i j
    have H := (hmn i j).trans (e.2.1 hn (norm_nonneg _) hnear)
    have h₃ : LinearFlow.Meter.Frame U₀ (kinetic x) := by
      unfold U₀
      rw [h.home.gridPhase_eq]
      exact (g.mode_frame h.home).2.1
    rw [ha.origin.mean_residual h₃] at H
    have ht' : |LinearFlow.Meter.cosine (metricSymbol (kinetic x-a)) i j| ≤ N^(-(2*δ))/4 := by
      refine (metric_cosine _ i j).trans ?_
      linarith only [hkin]
    have hadd (f g : Grid 4 → ℝ) : LinearFlow.Meter.cosine (f+g) i j =
        LinearFlow.Meter.cosine f i j + LinearFlow.Meter.cosine g i j := by
      simp only [LinearFlow.Meter.cosine,Pi.add_apply]
      ring
    rw [hadd] at H
    change |LinearFlow.Meter.cosine (LinearFlow.Meter.mean ν₀
      (ordinary (s.gridPhase (s.grid.firstFace y) x) (τ (-y)) a)) i j| ≤ _
    exact (by
      have h₁ := abs_le.mp H
      have h₂ := abs_le.mp ht'
      rw [abs_le]
      constructor <;> linarith only [h₁,h₂])
  have hv : StronglyMeasurable U₀.V := by
    unfold U₀
    rw [← h.home.phase_potential]
    exact s.potential_meas _ _
  have hu := RealAxis.HeatSymbol.time_pos (-y)
  have hy₀ : ∀ z, Decay.Prepared (U₀.V z) (Real.sqrt (τ (-y))) heatCost := by
    intro z
    unfold U₀
    rw [h.home.gridPhase_eq]
    intro ψ l hψ hl
    exact h.home.prior_prepared g.bound g.arc (Real.sqrt_pos.mpr hu) (Real.sq_sqrt hu.le).symm z hψ hl
  exact hband h.home.cube (h.home.principal_gridPhase _) hy₀ ha ht hπ hs hp
    (fun _ hu => k.charges hv ha hu ht hs.le he)

#print axioms segment_terminal
end Room
end Gauge
end Critical.Shield.Method.Vary
