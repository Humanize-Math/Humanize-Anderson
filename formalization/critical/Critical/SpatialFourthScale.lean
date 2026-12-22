import Critical.SpatialWeights
import Critical.JointDomain

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialFourthScaleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialFourthScaleProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {m : ℕ} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {κ t : ℝ} {G : KineticMatrix} (hG : matrixCube G (1/8))


open Method
open scoped ENNReal
namespace Fourth
local notation "V" => UnitTorusL2
local notation "α" => matrixHeat G hG

/-- A fourth-power bound that includes integrability. -/
def Cost (u : V) (A : ℝ) :=
  Integrable (fun x => ‖u x‖^4) ν ∧ fourth u ≤ A

variable {v : V} {B : ℝ}

theorem Cost.mono (h : Cost u A) (hab : A ≤ B) : Cost u B := ⟨h.1,h.2.trans hab⟩

theorem Cost.of_size (h : ∀ᵐ x ∂ν, ‖u x‖ ≤ A) : Cost u (A^2*‖u‖^2) := by
  have hu : Integrable (fun x => ‖u x‖^2) ν := by
    exact (Lp.memLp u).integrable_norm_pow (p:=2) (by decide)
  have hv : ∀ᵐ x ∂ν, ‖‖u x‖^4‖ ≤ A^2*‖u x‖^2 := by
    filter_upwards [h] with x hx
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖u x‖^4),show ‖u x‖^4=‖u x‖^2 * ‖u x‖^2 from pow_add _ 2 2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg _)
  have he := (hu.const_mul (A^2)).mono'
    ((Lp.stronglyMeasurable u).norm.pow 4).aestronglyMeasurable hv
  refine ⟨he,(integral_mono_ae he (hu.const_mul (A^2)) (hv.mono fun _ hx =>
    (Real.le_norm_self _).trans hx)).trans_eq ?_⟩
  rw [integral_const_mul,complexL2_integral_norm_sq]

private theorem plus (a b : ℂ) : ‖a+b‖^4 ≤ 8*‖a‖^4 + 8*‖b‖^4 := by
  have h : ‖a+b‖^2 ≤ 2*(‖a‖^2+‖b‖^2) := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2,
      sq_nonneg (‖a‖-‖b‖)]
  linarith only [pow_le_pow_left₀ (sq_nonneg _) h 2,sq_nonneg (‖a‖^2-‖b‖^2)]

theorem Cost.add (h : Cost u A) (g : Cost v B) : Cost (u+v) (8*A+8*B) := by
  have hh := h.1.const_mul 8
  have hg := g.1.const_mul 8
  have hl : ∀ᵐ x ∂ν, ‖‖(u+v) x‖^4‖ ≤ 8*‖u x‖^4+8*‖v x‖^4 := by
    filter_upwards [Lp.coeFn_add u v] with x hx
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖(u+v) x‖^4),hx,Pi.add_apply]
    exact plus _ _
  have he := (hh.add hg).mono'
    ((Lp.stronglyMeasurable (u+v)).norm.pow 4).aestronglyMeasurable hl
  refine ⟨he,(integral_mono_ae he (hh.add hg) (hl.mono fun _ hx =>
    (Real.le_norm_self _).trans hx)).trans ?_⟩
  rw [integral_add' hh hg,integral_const_mul,integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h.2 (by norm_num))
    (mul_le_mul_of_nonneg_left g.2 (by norm_num))

theorem Cost.limit {f : ℕ → V} (ha : 0 ≤ A) (hf : ∀ i, Cost (f i) A)
    (ht : Tendsto f atTop (𝓝 u)) : Cost u A := by
  have h : Graph.extended u ≤ ENNReal.ofReal A := by
    refine (Graph.sublevel (ENNReal.ofReal A)).mem_of_tendsto ht (.of_forall fun i => ?_)
    change Graph.extended (f i) ≤ ENNReal.ofReal A
    rw [Graph.extended,← ofReal_integral_eq_lintegral_ofReal (hf i).1
      (.of_forall fun _ => by positivity)]
    exact ENNReal.ofReal_le_ofReal (hf i).2
  refine ⟨⟨((Lp.stronglyMeasurable u).norm.pow 4).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => by positivity)).mpr
      (h.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [Graph.fourth_eq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal ha)

end Fourth
end Critical.Shield.Spatial
