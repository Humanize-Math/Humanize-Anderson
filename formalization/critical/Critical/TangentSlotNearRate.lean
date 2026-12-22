import Critical.TangentSlotNearStation

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot.Thermal
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Topology Set
open Decay Tangent.Even
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance nearRateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance nearRateVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "Ends" => UnitTorus × UnitTorus
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
variable {t : ℝ} (ht : 0 < t) (T : Op) (a b : Fn)
variable {r κ : ℝ}



open Board Tangent
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
  {p : ℕ} {Y L D : ℝ} {M : Z → Op}


def quietRate (κ R r : ℝ) := Real.exp (-(κ/3000*(R/r)))

theorem quietRate_pos (κ R r : ℝ) : 0 < quietRate κ R r := Real.exp_pos _

theorem shade_lost (hκ : 0 < κ) (hr : 0 < r) (hu : r ≤ 1) {x y : UnitTorus}
    {u : Ends} {R : ℝ} (hd : R/1000 ≤ dist u.1 x + dist u.2 y) :
    shade (radial x r κ) (radial y r κ) u ≤ quietRate κ R r := by
  refine (shade_le hκ hr hu x y u).trans ?_
  rw [quietRate,Real.exp_le_exp,neg_le_neg_iff,
    show κ/3000*(R/r) = κ/(3*r)*(R/1000) by ring]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

/-- Use the improved kernel moment only when both integration variables
are near their respective testing centers. -/
theorem screen_located (hp : p ≠ 0) (hT : AEStronglyMeasurable M μ) (hy : 0 ≤ Y)
    (x y : UnitTorus) {R : ℝ}
    (hb : ∀ u, Capped μ (2*p) (fun z => Reading.report ht (M z) u) Y)
    (hl : ∀ u : Ends, dist u.1 x + dist u.2 y < R/1000 →
      Capped μ (2*p) (fun z => Reading.report ht (M z) u) (quietRate κ R r*Y))
    (hκ : 0 < κ) (hr : 0 < r) (hu : r ≤ 1) (hL : 0 ≤ L) (hD : 0 ≤ D)
    {F G : Z → H}
    (hF : ∀ᵐ z ∂μ, LocalLeg (warm_pos ht) (F z) x r κ L)
    (hG : ∀ᵐ z ∂μ, LocalLeg (warm_pos ht) (G z) y r κ D) :
    Capped μ (2*p) (fun z => ((t^3:ℝ):ℂ)*⟪F z,M z (G z)⟫_ℂ)
      ((L*D)*(radialCost (half_pos hκ) * r^4*(quietRate κ R r*Y))) := by
  have hw := (quietRate_pos κ R r).le
  refine screened_pair ht hp hT (mul_nonneg hw hy) x y ?_ hκ hr hu hL hD hF hG
  intro u
  let c := shade (radial x r κ) (radial y r κ) u
  have hc : 0 ≤ c := (shade_pos _ _ _).le
  have h₁ (z : Z) : ‖(c:ℂ)*Reading.report ht (M z) u‖ = c*‖Reading.report ht (M z) u‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hc]
  by_cases hd : dist u.1 x + dist u.2 y < R/1000
  · have hs : c ≤ 1 := (shade_le hκ hr hu x y u).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    exact (hl u hd).major (.of_forall fun z => (h₁ z).trans_le
      (mul_le_of_le_one_left (norm_nonneg _) hs))
  exact (hb u).weighted hw (.of_forall fun z => (h₁ z).trans_le
    (mul_le_mul_of_nonneg_right (shade_lost hκ hr hu (not_lt.mp hd)) (norm_nonneg _)))

end Critical.Shield.Method.Vary.Gauge.Shot.Thermal

