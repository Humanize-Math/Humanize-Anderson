import PaperAlignment.CommonPhiLowIntegral

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiWalkIntegralFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)

namespace Micro
variable {U V P : UnitTorusOperator} {A : Hamiltonian}
  {δ c t M : ℝ} {e : UnitTorusL2} {x u v : UnitTorusDomain}


variable {s : ℝ} {a : RealAxis.HeatSymbol}

local notation "f₀" => Mass.unitVector
variable {G H : KineticMatrix} {hH : matrixCube H (1/8)} {r : ℝ} {Z : Type}
  [MeasurableSpace Z] (p : Exposure Z hH s δ) (z : Z)
local notation "α₀" => matrixHeat H hH

theorem walk_triangle {k a b d : ℝ} (hk : 0 < k) (hx : 0 ≤ a) (hy : a ≤ b+d) :
    k*a^2 ≤ (k+1)*(b^2+k*d^2) := by
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hy 2) hk.le, sq_nonneg (b-k*d)]

variable {μ : Measure Z} [IsProbabilityMeasure μ] {R S F : Z → UnitTorusOperator}

def costAt (δ t : ℝ) (R : UnitTorusOperator) := δ*‖fluctuation t R‖^2

theorem walk_start (hR : Integrable R μ) (hV : Integrable F μ) (hd : 0 < δ)
    (h : ∀ z, costAt δ t (R z) ≤ t*driftRate t (R z) + t*readMode (F z)) :
    (∫ z, costAt δ t (R z) ∂μ) ≤ t*driftRate t (∫ z, R z ∂μ) + t*readMode (∫ z, F z ∂μ) ∧
    Integrable (fun z => costAt δ t (R z)) μ := by
  have hf : Integrable (fun z => readMode (F z)) μ := readMode.integrable_comp hV
  have hu := ((integrable_drift hR t).const_mul t).add (hf.const_mul t)
  have hc : Continuous (costAt δ t) := by unfold costAt fluctuation; fun_prop
  have hi : Integrable (fun z => costAt δ t (R z)) μ := by
    refine hu.mono' (hc.comp_aestronglyMeasurable hR.aestronglyMeasurable) (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ costAt δ t (R z) from mul_nonneg hd.le (sq_nonneg _))]
    exact h z
  refine ⟨(integral_mono hi hu h).trans_eq ?_,hi⟩
  rw [integral_add' ((integrable_drift hR t).const_mul t) (hf.const_mul t),
    integral_const_mul,integral_const_mul,drift_mean hR,readMode.integral_comp_comm hV]

theorem walk_step {k X : ℝ} {a b : ℝ}
    (hR : Integrable R μ) (hS : Integrable S μ) (hd : 0 < δ) (hk : 0 < k)
    (hc : Integrable (fun z => costAt δ s (S z)) μ)
    (h₀ : (∫ z, costAt δ s (S z) ∂μ) ≤ k^2*X)
    (h : ∀ z, δ*‖fluctuation t (R z) - fluctuation s (S z)‖^2 ≤
      a*driftRate t (R z) - b*driftRate s (S z))
    (h₁ : a*driftRate t (∫ z, R z ∂μ) - b*driftRate s (∫ z, S z ∂μ) ≤ X) :
    (∫ z, costAt δ t (R z) ∂μ) ≤ (k+1)^2*X ∧
    Integrable (fun z => costAt δ t (R z)) μ := by
  have hu := ((integrable_drift hR t).const_mul a).sub ((integrable_drift hS s).const_mul b)
  have hv := (hc.add (hu.const_mul k)).const_mul (k+1)
  have hp (z) : k*costAt δ t (R z) ≤ (k+1)*(costAt δ s (S z) +
      k*(a*driftRate t (R z) - b*driftRate s (S z))) := by
    let x := fluctuation t (R z)
    let y := fluctuation s (S z)
    have he : ‖x‖ ≤ ‖y‖+‖x-y‖ := by simpa [add_comm y] using norm_add_le y (x-y)
    have hh := mul_le_mul_of_nonneg_left (walk_triangle hk (norm_nonneg _) he) hd.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (h z) hk.le)) (show 0 ≤ k+1 by positivity))
    unfold costAt
    unfold x y at hh
    linarith only [hh]
  have hm : Continuous (costAt δ t) := by unfold costAt fluctuation; fun_prop
  have hx : Integrable (fun z => costAt δ t (R z)) μ := by
    refine (hv.div_const k).mono' (hm.comp_aestronglyMeasurable hR.aestronglyMeasurable)
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ costAt δ t (R z) from mul_nonneg hd.le (sq_nonneg _))]
    exact (le_div_iff₀' hk).mpr (hp z)
  have hh := integral_mono (hx.const_mul k) hv hp
  rw [integral_const_mul,integral_const_mul,integral_add' hc (hu.const_mul k),integral_const_mul,
    integral_sub' ((integrable_drift hR t).const_mul a) ((integrable_drift hS s).const_mul b),
    integral_const_mul,integral_const_mul,drift_mean hR,drift_mean hS] at hh
  refine ⟨?_,hx⟩
  apply le_of_mul_le_mul_left _ hk
  refine hh.trans ((mul_le_mul_of_nonneg_left
    (add_le_add h₀ (mul_le_mul_of_nonneg_left h₁ hk.le))
      (show 0 ≤ k+1 by positivity)).trans_eq ?_)
  ring

end Micro
end PhiPlane
end Critical.Shield.Prescribed
