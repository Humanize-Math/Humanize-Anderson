import Critical.TransitArcMeanPoint
import Critical.TransitArcMeanCoefficient

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 350000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcMeanSignalSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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


local notation "mode" => torusOperatorMode 1
variable {U : (ℕ → Ω) → Op} {i j : Fin 4}

def signal (t : ℝ) (x : Coordinates.Kinetic) (Q : (ℕ → Ω) → Op) (k : Grid 4) (z : ℕ → Ω) :=
  differential (mode k) (refSum t x k) (Q z)

theorem signal_integrable (q : Integrable Q μ₀) (t : ℝ) (x : Coordinates.Kinetic) (k : Grid 4) :
    Integrable (signal t x Q k) μ₀ := by
  have hc : Continuous (fun V : Op => entry (mode k) V) := by
    unfold entry
    fun_prop
  refine Integrable.const_mul (?_ : Integrable (fun z => entry (mode k) (Q z)) μ₀) _
  refine q.norm.mono' (hc.comp_aestronglyMeasurable q.aestronglyMeasurable) (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [(torusOperatorMode_orthonormal 1).norm_eq_one,one_mul]
  simpa only [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one] using
    (Q z).le_opNorm (mode k)

theorem signal_difference {X Y : (ℕ → Ω) → ℝ}
    (ht : 0 < t) (hu : t ≤ 1) (hx : ‖x‖ ≤ 1/8) (ha : ‖a‖ ≤ 1/8)
    (hq : Integrable Q μ₀) (hu' : Integrable U μ₀)
    (hX : Integrable X μ₀) (hY : Integrable Y μ₀)
    (h₁ : ∀ᵐ z ∂μ₀, MeanLow t i j (Q z) (X z))
    (h₂ : ∀ᵐ z ∂μ₀, MeanLow t i j (U z-Q z) (Y z)) :
    |cosine (mean μ₀ (signal t a U)) i j - cosine (mean μ₀ (signal t x Q)) i j| ≤
      2097152*‖x-a‖/t*(∫ z, X z ∂μ₀) + 1048612/t*(∫ z, Y z ∂μ₀) := by
  let F := fun k z => signal t a U k z - signal t x Q k z
  have he : mean μ₀ F = mean μ₀ (signal t a U) - mean μ₀ (signal t x Q) := by
    funext k
    exact integral_sub (signal_integrable hu' t a k) (signal_integrable hq t x k)
  have he' : cosine (mean μ₀ F) i j = cosine (mean μ₀ (signal t a U)) i j -
      cosine (mean μ₀ (signal t x Q)) i j := by
    rw [he]
    simp only [cosine,Pi.sub_apply]
    ring
  have hf (k) : Integrable (F k) μ₀ :=
    (signal_integrable hu' t a k).sub (signal_integrable hq t x k)
  have h₃ := hX.const_mul (2097152*‖x-a‖/t)
  have h₄ := hY.const_mul (1048612/t)
  rw [← he']
  refine (cosine_average hf (h₃.add h₄) ?_).trans_eq ?_
  · filter_upwards [h₁,h₂] with z hq' hv
    exact hq'.difference hv ht hu hx ha
  change (∫ z, 2097152*‖x-a‖/t*X z + 1048612/t*Y z ∂μ₀) = _
  rw [integral_add h₃ h₄,integral_const_mul,integral_const_mul]

end Critical.LinearFlow.Meter
