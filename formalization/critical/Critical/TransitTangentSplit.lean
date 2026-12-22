import Critical.TransitTangentPotential
import Critical.TransitTangentTest
import Critical.MeterSandwich

noncomputable section
namespace Critical.Shield.Method.Vary.Lens
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Trajectory.FirstContact RealAxis.HeatSymbol
open scoped FixedMass NNReal InnerProductSpace
local instance transitTangentSplitInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 820000


open Gauge.Shot

variable {Y : Type} [MeasurableSpace Y] {β σ Z : ℝ} (d : Contact Y β) (z : Y)
  (v : Trajectory.Body) (H D : Operator)

local notation "R" => d.d.atDamping σ z
local notation "F" => d.a.F d.s
local notation "K" => d.a.shortGreen d.s
local notation "G" => d.G z
local notation "V" => d.b.V z

theorem outer_green :
    (F)*(G) = d.P*(1-(V)*(G)) ∧ (G)*(F) = (1-(G)*(V))*d.P := by
  obtain ⟨hl,hr⟩ := Contact.outer_legs d.a d.s
  change (F)*(K) = d.P at hl
  change (K)*(F) = d.P at hr
  have he := inverse_step (H := V) d.frozen_free (d.inverse z) (d.screened_add z)
  have he' := inverse_step (H := -(V)) (d.inverse z) d.frozen_free
    (fun u => by rw [d.screened_add,ContinuousLinearMap.neg_apply,add_neg_cancel_right])
  rw [mul_neg,neg_mul] at he'
  have hu : (K) - (G) = (G)*(V)*(K) := by rw [← neg_inj,← he',neg_sub]
  constructor
  · have hh : (K)*(1-(V)*(G)) = (G) := by rw [mul_sub,mul_one,← mul_assoc,← he,sub_sub_cancel]
    rw [← hl,mul_assoc,hh]
  have hh : (1-(G)*(V))*(K) = (G) := by rw [sub_mul,one_mul,← hu,sub_sub_cancel]
  rw [← hr,← mul_assoc,hh]

def marked (σ : ℝ) :=
  -((d.d.atDamping σ z)*(F)*(G)*(insertion d z v + D*(G))*(F)*(d.d.atDamping σ z))

/-- The portion due solely to moving the reference, with the physical
operator and the active masks held fixed. -/
def drift (σ : ℝ) :=
  fderiv ℝ (response σ) (triple d z) (jet v,H,0) - marked d z v 0 σ

theorem split (hs : 0 < σ) :
    fderiv ℝ (response σ) (triple d z) (jet v,H,D) =
      marked d z v D σ + drift d z v H σ := by
  have he : (jet v,H,D) = ((jet v,H,0):Triple) + (0,0,D) := by simp
  rw [he,map_add,potential_jet d z D hs,mul_assoc (R) d.P,← (outer_green d z).1,
    mul_assoc _ (1-(G)*(V)) d.P,← (outer_green d z).2,drift,marked,marked,zero_mul,add_zero]
  simp only [mul_add,mul_assoc,add_mul]
  abel

theorem marked_eq :
    marked d z v D σ = ((d.base^2 : ℝ):ℂ) • ((R)*(F)*sandwich d z v D*(F)*(R)) := by
  rw [marked,Gauge.Shot.sandwich,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,smul_smul,
    ← Complex.ofReal_mul,mul_neg,mul_inv_cancel₀ (pow_ne_zero _ d.base_pos.ne'),
    Complex.ofReal_neg,Complex.ofReal_one,neg_smul,one_smul]
  simp only [mul_assoc]

theorem scalar_split {f : Fourier → ℝ} (hs : 0 < σ) (hf : RealAxis.Controlled Z f) :
    fderiv ℝ (scalar σ f) (triple d z) (jet v,H,D) =
      fderiv ℝ f (image (R)) (image (marked d z v D σ)) +
      fderiv ℝ f (image (R)) (image (drift d z v H σ)) := by
  have hh : ContDiff ℝ 1 f := hf.smooth.of_le (by simp)
  have hc := (response_smooth d z hs).differentiableAt le_rfl
  have ht := ((hh.differentiable le_rfl _).hasFDerivAt.comp (triple d z)
    (image.hasFDerivAt.comp (triple d z) hc.hasFDerivAt)).fderiv
  unfold scalar
  change fderiv ℝ (f ∘ image ∘ response σ) _ _ = _
  rw [ht,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,split d z v H D hs,
    (damp_spec d z hs).2,map_add,map_add]
  rfl

end Critical.Shield.Method.Vary.Lens
