import Critical.ResidualTree
import Critical.ResidualSquare

/-! Variance from the local moment, off-diagonal decay and
independence of a pair of finite-radius surrogates. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsTotalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsTotalTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}


variable {Z₀ : Fin p₀.n → Fin p₀.n → Ω → ℂ}

theorem Separated.total (h : Separated P p₀ Z₀ M₀ E D κ) (hl : 32*D ≤ L)
    (he : E*Real.exp (-(κ/64)*L) ≤ M₀)
    (hx : ∀ z, X z = ∑ i, ∑ j, Z₀ i j z) :
    (∫ z, ‖centeredRead P X z‖^2 ∂μ) ≤ 12*M₀^2*(row L κ)^3 := by
  let F (a : Fin p₀.n × Fin p₀.n) := Z₀ a.1 a.2
  have hw := h.lower
  have hd := h.distance
  have hm := h.cost
  have hk := h.decay
  have hh : 0 < L := lt_of_lt_of_le (by positivity) hl
  have ht (z) : X z = ∑ a, F a z := by rw [Fintype.sum_prod_type]; exact hx z
  refine (square_sum (L := F) (fun a => h.moment a.1 a.2) ht).trans
    (full_sum p₀ hw h.upper hh hk (by positivity : 0 ≤ 12*M₀^2)
      (fun a b => ‖covar P (F a) (F b)‖) ?_)
  intro i j k l
  let s := span (p₀.center i) (p₀.center j) (p₀.center k) (p₀.center l)
  by_cases hs : s < L*w
  · refine ((h.moment i j).cov (h.moment k l)).trans
      (le_trans ?_ (le_mul_of_one_le_right (by positivity : 0 ≤ w^4*(12*M₀^2)) (span_short hs)))
    linarith only [show 0 ≤ w^4*M₀^2 by positivity]
  have hr := le_of_not_gt hs
  have ha := h.ext
  refine (h.large i j k l ((mul_le_mul_of_nonneg_right hl hw.le).trans hr)).trans ?_
  refine (mul_le_mul_of_nonneg_left (span_long hw hk hr)
    (by positivity : 0 ≤ w^4*(12*M₀*E))).trans ?_
  rw [← mul_assoc (w^4*(12*M₀*E))]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (mul_nonneg (edge_nn _ _ _ _ _)
    (edge_nn _ _ _ _ _)) (edge_nn _ _ _ _ _))
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ w^4*M₀ by positivity)]

end Residual

end Critical.Trajectory.FirstContact.Outer
