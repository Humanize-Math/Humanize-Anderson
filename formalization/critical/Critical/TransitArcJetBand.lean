import Critical.MeterAffine
import Critical.RingsShape

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body Collar
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate ContDiff
local instance arcKineticBandInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
local notation "State" => Trajectory.Body
local notation "H" => UnitTorusL2
local notation "D₀" => UnitTorusDomain

namespace Gauge
namespace JetCut

variable {k ε : ℝ} {p : Shape k} {u u₀ : D₀}

abbrev jet (p : Shape k) (i : Fin 4) :=
  unitCutoffJetMultiplier (complexify p.θ) p.smooth i 1

theorem norm_grad (u : D₀) (i : Fin 4) :
    ‖unitDomainDerivative i u‖ ≤ ‖torusFreeGenerator 1 u‖ := by
  have he : ‖unitDerivativeGreen i‖ ≤ 1 := torusFourierMultiplier_norm_le _ _ _
  exact ((unitDerivativeGreen i).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) he)

theorem flat_jet {x : UnitTorus} {a : ℝ} (hf : ∀ᶠ y in 𝓝 x, p.θ y = a) (i : Fin 4) :
    unitCutoffJet (complexify p.θ) i 1 x = 0 := by
  let z := torusRepresentative4 1 x
  have hp : Continuous (torusProjection4 1) :=
    continuous_pi fun j => (AddCircle.continuous_mk' 1).comp (continuous_apply j)
  have h : Tendsto (torusProjection4 1) (𝓝 z) (𝓝 x) := by
    simpa only [z,torusProjection4_representative] using hp.tendsto z
  have he : (fun y : Coordinates 4 => complexify p.θ (torusProjection4 1 y)) =ᶠ[𝓝 z]
      fun _ => (a:ℂ) := (h.eventually hf).mono fun _ hy => congrArg Complex.ofReal hy
  have hn := (he.fderiv (𝕜 := ℝ)).eq_of_nhds
  change fderiv ℝ (fun y : Coordinates 4 => complexify p.θ (torusProjection4 1 y)) z
    (Pi.single i (1:ℝ)) = 0
  rw [hn]
  simp

def Flat (p : Shape k) (u₀ : D₀) (a : ℝ) :=
  ∀ᵐ x ∂(volume : Measure UnitTorus), (u₀:H) x ≠ 0 → ∀ᶠ y in 𝓝 x, p.θ y = a

theorem Flat.small {a : ℝ} (hf : Flat p u₀ a) (i : Fin 4)
    (hu : ‖(u:H)-(u₀:H)‖ ≤ ε) (hk : 0 ≤ k) :
    ‖jet p i (u:H)‖ ≤ k*ε := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu hk)
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hf,unitCutoffJetMultiplier_coe (complexify p.θ) p.smooth i 1 (u:H),
    Lp.coeFn_sub (u:H) (u₀:H)] with x he hd hs
  rw [hs,Pi.sub_apply]
  unfold jet
  rw [hd,norm_mul]
  by_cases hx : (u₀:H) x = 0
  · rw [hx,sub_zero]
    exact mul_le_mul_of_nonneg_right (p.jet i x) (norm_nonneg _)
  rw [flat_jet (he hx) i,norm_zero,zero_mul]
  positivity

theorem Flat.inside (hf : Flat p u₀ 1) (hu : ‖(u:H)-(u₀:H)‖ ≤ ε) :
    ‖(u:H)-(p.cut u:H)‖ ≤ ε := by
  refine le_trans (Lp.norm_le_norm_of_ae_le ?_) hu
  filter_upwards [hf,p.ae u,Lp.coeFn_sub (u:H) (p.cut u:H),
    Lp.coeFn_sub (u:H) (u₀:H)] with x he hd hs ht
  rw [hs,ht,Pi.sub_apply,Pi.sub_apply,hd]
  by_cases hx : (u₀:H) x = 0
  · rw [hx,sub_zero,←one_sub_mul,←Complex.ofReal_one,←Complex.ofReal_sub,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr (p.interval x).2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (p.interval x).1)
  rw [(he hx).self_of_nhds,Complex.ofReal_one,one_mul,sub_self,norm_zero]
  exact norm_nonneg _

theorem Flat.outside (hf : Flat p u₀ 0) (hu : ‖(u:H)-(u₀:H)‖ ≤ ε) :
    ‖(p.cut u:H)‖ ≤ ε := by
  refine le_trans (Lp.norm_le_norm_of_ae_le ?_) hu
  filter_upwards [hf,p.ae u,Lp.coeFn_sub (u:H) (u₀:H)] with x he hd ht
  rw [ht,Pi.sub_apply,hd]
  by_cases hx : (u₀:H) x = 0
  · rw [hx,sub_zero,norm_mul,Complex.norm_real,Real.norm_of_nonneg (p.interval x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (p.interval x).2
  rw [(he hx).self_of_nhds,Complex.ofReal_zero,zero_mul,norm_zero]
  exact norm_nonneg _

end JetCut
end Gauge
end Critical.Shield.Method.Vary
