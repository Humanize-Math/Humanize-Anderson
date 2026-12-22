import Critical.TransitArcMotionDecay
import Critical.TransitArcLegOuterLift

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcMotionSiteSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield Shield.Alarm Shield.Alarm.Mass Shield.Alarm.OffBall Seed ProbabilityTheory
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

variable {i j : Fin b.n} {r : ℝ} {hr : 0 < r}

local notation "μ₂" => (Measure.prod μ₀ μ₀)

open Shield.Method
open scoped ScoreNoise
variable {S : Set UnitTorus}
local notation "vol₀" => (volume : Measure UnitTorus)

variable {T : localNoise univ → Op}

open Tangent.Even.Pieces

variable [StandardBorelSpace Ω] {x y : UnitTorus}

variable {C α ξ M : ℝ}


open Shield.Alarm.OffBall.Source
variable {γ : ℝ} {p₀ q₀ : UnitTorus}


variable {β δ ρ : ℝ} {a' a₀' : Coordinates.Kinetic}

variable {u : Coordinates.Kinetic} {hr' : 0 < t/512}

variable {c H : ℝ} {i : UnitTorus}

def MotionSite (μ : Measure ((ℕ → Ω) × (ℕ → Ω))) (hr : 0 < r)
    (Q : (ℕ → Ω) → Op) (p : UnitTorus) (w B β γ : ℝ) :=
  ∀ i, ∃ E : ℝ, 0 ≤ E ∧ edge γ w p i*E ≤ B ∧
    ∀ᵐ v ∂μ, MotionRow hr (twinGap Q v) i w E β ∧ MotionCol hr (twinGap Q v) i w E β

def MotionStable (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hr : 0 < r) (Q : (ℕ → Ω) → Op) (w L₀ H c : ℝ) :=
  ∀ x : UnitTorus, ∀ R, L₀*w ≤ R →
    ∀ᵐ v ∂Twin.law μ₀ (rawInfo W (Metric.closedBall x (R/4))).le,
      ∀ i, dist i x ≤ R/32 → ∀ z, w^2*‖physicalHeatSmoothedKernel hr (Q v.1) (i,z) -
        physicalHeatSmoothedKernel hr (Q v.2) (i,z)‖ ≤ H*Real.exp (-c*(R/w))

variable {L₀ : ℝ}

theorem MotionStable.site (h : MotionStable W hr Q w L₀ H c)
    (hw : 0 < w) (hb : 0 < β) (hd : 0 ≤ D) (hh : 0 ≤ H) (hg : 0 < γ)
    (hp : ∀ v, OuterCap hr (Q v) w D β)
    (hs : ∀ v f g, ⟪Q v f,g⟫_ℂ = ⟪f,Q v g⟫_ℂ)
    (hR : L₀*w ≤ R) (hR' : 0 ≤ R) (hx : dist p₀ x ≤ R/64) :
    MotionSite (Twin.law μ₀ (rawInfo W (Metric.closedBall x (R/4))).le) hr Q p₀ w
      ((2*D+H)*Real.exp (-min (c/2) (γ/64)*(R/w))) (β/2) γ := by
  intro i
  have he (v : (ℕ → Ω) × (ℕ → Ω)) (f g : E₀) :
      ⟪twinGap Q v f,g⟫_ℂ = ⟪f,twinGap Q v g⟫_ℂ := by
    simp only [twinGap,ContinuousLinearMap.sub_apply,inner_sub_left,inner_sub_right,hs]
  have hb' : 0 ≤ 2*D+H := by positivity
  have ht (v : (ℕ → Ω) × (ℕ → Ω)) : MotionRow hr (twinGap Q v) i w (2*D+H) β :=
    motion_row (hp v.1) (hp v.2) hw hd hh
  by_cases hi : dist i x ≤ R/32
  · refine ⟨(2*D+H)*Real.exp (-(c/2)*(R/w)),by positivity,?_,?_⟩
    · have ha : edge γ w p₀ i ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg.le) (div_nonneg dist_nonneg hw.le))
      refine (mul_le_of_le_one_left (by positivity) ha).trans ?_
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (by positivity))) hb'
    filter_upwards [h x R hR] with v hv
    have hu : MotionRow hr (twinGap Q v) i w ((2*D+H)*Real.exp (-(c/2)*(R/w))) (β/2) := by
      apply (ht v).decay hw hb'
      intro z
      simp only [twinGap,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,inner_sub_right]
      exact (hv i hi z).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
        (by positivity : 0 ≤ 2*D)) (Real.exp_pos _).le)
    exact ⟨hu,hu.toCol (he v)⟩
  refine ⟨2*D+H,hb',?_,.of_forall fun v => ?_⟩
  · rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hb'
    apply Real.exp_le_exp.mpr
    have hl : R/64 ≤ dist p₀ i := by linarith only [hx,hi,dist_triangle i p₀ x,dist_comm i p₀]
    rw [neg_mul,neg_mul]
    apply neg_le_neg
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (div_nonneg hR' hw.le)).trans ?_
    rw [show γ/64*(R/w) = γ*(R/64/w) by ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hl hw.le) hg.le
  have hu := (ht v).decrease hw hb' hb
  exact ⟨hu,hu.toCol (he v)⟩

end Critical.LinearFlow.Meter
