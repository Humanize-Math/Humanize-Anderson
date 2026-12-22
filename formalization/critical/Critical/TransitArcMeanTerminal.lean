import Critical.TransitArcMeanKernel
import Critical.TransitArcMeanBound

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 350000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcMeanTerminalSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm Shield.Alarm.Mass Shield.Alarm.OffBall Seed ProbabilityTheory
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {F G : (ℕ → Ω) → E₀} {t w A B K D κ R : ℝ} {b : Seed.Cover w}
local notation "ν₀" => Seed.product P

open Tangent.Even Trajectory.FirstContact.Outer.Modulation
local notation "μ₀" => (Seed.product P : Measure (ℕ → Ω))
variable {f : Fin b.n → (ℕ → Ω) → E₀}

open RealAxis
variable {a₀ : HeatSymbol} {a L : Coordinates.Kinetic} {s η σ N Z : ℝ}
  {p : Seed.Cover (Real.sqrt t)} {d : Modes.Sample (ℕ → Ω)} {Q : (ℕ → Ω) → Op}



open TwoLoop.Return.Difference Trajectory.Body
variable {ξ : ℝ}

variable {x : Coordinates.Kinetic} {M : ℝ}

theorem Secure.mean_terminal (h : Secure d t a M) (g : Frame d x)
    (hx : ‖x‖ ≤ 1/8) (hu : t ≤ 1) (hr : 0 < t/512) (hk : 0 < κ)
    (hN : 0 < N) (hc : 0 ≤ K) (hK : K ≤ legLimit ξ N)
    (hw : FlatWindow κ ξ N)
    (h₁ : KernelRowData W p hr (switchedColumn d h.positive hx h.small)
      (K*(t*(Real.sqrt N)⁻¹)) D κ) (i j : Fin 4) :
    |cosine (mean μ₀ (residual d t x a)) i j| ≤
      2101266*(N^ξ*(Real.sqrt N)⁻¹) + 524288*‖x-a‖^2 := by
  obtain ⟨Y,hY,hY',h₂⟩ := mean_kernel h.positive hu hr hk (by positivity) hc hK hw h₁ i j
  have he (k : Grid 4) : Integrable (residual d t x a k) μ₀ := by
    simp_rw [show residual d t x a k = fun z => ordinary d t a k z + metricSymbol (x-a) k
      from funext (h.read_residual g k)]
    exact ((h.ordinary_mem k).integrable one_le_two).add (integrable_const _)
  have hy : Integrable (fun z => 2101266*Y z + 524288*‖x-a‖^2) μ₀ :=
    (hY.const_mul _).add (integrable_const _)
  refine (cosine_average he hy ?_).trans ?_
  · filter_upwards [h₂] with z hz
    exact hz.estimate h g hx hu z
  rw [integral_add (hY.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,measureReal_univ_eq_one,one_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left hY' (by norm_num)) le_rfl

end Critical.LinearFlow.Meter
