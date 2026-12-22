import PaperAlignment.EarlierStripLeg
import PaperAlignment.EarlierPanelDecay

/-! A deterministic kernel envelope independent of the selected environments. Half of its exponential can be kept for any distance crossing. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierStripKernelUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 4200000
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 120000
set_option Elab.async false

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Board
open scoped ContinuousMap
open Shot.Thermal Shot.Backheat



local notation "H" => UnitTorusL2
variable {r R κ D M E t : ℝ} {x : UnitTorus} {ht : 0 < t} {f g : H}


local instance earlierStripKernelVol : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "PT" => UnitTorus × UnitTorus
local notation "Op" => UnitTorusOperator


open Tangent Tangent.Even Tangent.Even.Pieces
local notation "UV" => UnitTorusL2

variable {L w b δ σ : ℝ} {p : PT}

variable {K₁ : PT → ℂ}
def stripEnvelope (p : PT) (r κ D : ℝ) (u : PT) :=
  D * Real.exp (-(κ/3 * ((dist u.1 p.1 + dist u.2 p.2)/r)))

def StripKernel (p : PT) (r κ D : ℝ) (K₁ : PT → ℂ) :=
  Integrable K₁ ν₂ ∧ ∀ u, ‖K₁ u‖ ≤ stripEnvelope p r (2*κ) D u

theorem strip_envelope_int (p : PT) (r κ D : ℝ) :
    Integrable (stripEnvelope p r κ D) ν₂ := by
  have hc : Continuous (stripEnvelope p r κ D) := by unfold stripEnvelope; fun_prop
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem strip_envelope_mass (hD : 0 ≤ D) (hr : 0 < r) (hk : 0 < κ) (p : PT) :
    (∫ u, stripEnvelope p r κ D u ∂ν₂) ≤ D*(radialCost (show 0 < κ/4 by positivity)*r^4)^2 := by
  have he : stripEnvelope p r κ D = fun u => D * earlierPairFee p r (κ/4) u := by
    funext u
    unfold stripEnvelope earlierPairFee taperLeg
    simp only [ContinuousMap.coe_mk,sq,←Real.exp_add]
    congr 2
    ring
  rw [he,integral_const_mul]
  exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_iff.mp
    (earlier_pair_volume (show 0 < κ/4 by positivity) hr p)).2) hD

theorem StripKernel.scale (h : StripKernel p r κ D K₁) (hM : 0 ≤ M) :
    StripKernel p r κ (M*D) (fun u => (M:ℂ)*K₁ u) := by
  refine ⟨h.1.const_mul _,fun u => ?_⟩
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hM]
  exact (mul_le_mul_of_nonneg_left (h.2 u) hM).trans_eq (mul_assoc _ _ _).symm

theorem StripKernel.far (h : StripKernel p r κ D K₁) (hD : 0 ≤ D) (hr : 0 < r) (hk : 0 < κ)
    (u : PT) {m₀ : ℝ} (hm : m₀*r ≤ dist u.1 p.1 + dist u.2 p.2) :
    ‖K₁ u‖ ≤ Real.exp (-(κ/3*m₀))*stripEnvelope p r κ D u := by
  refine (h.2 u).trans ?_
  unfold stripEnvelope
  rw [mul_left_comm _ D,←Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hD
  have hw := mul_le_mul_of_nonneg_left ((le_div_iff₀ hr).mpr hm) hk.le
  linarith only [hw]

theorem StripKernel.price (h : StripKernel p r κ D K₁) (hD : 0 ≤ D) (hr : 0 < r) (hk : 0 < κ) :
    PriceKernel p r κ (D*(radialCost (show 0 < κ/4 by positivity)*r^4)^2) K₁ := by
  refine ⟨h.1,stripEnvelope p r κ D,strip_envelope_int _ _ _ _,strip_envelope_mass hD hr hk p,?_⟩
  intro u
  constructor
  · simpa only [mul_zero,neg_zero,Real.exp_zero,one_mul] using h.far hD hr hk u
      (m₀:=0) (by rw [zero_mul]; exact add_nonneg dist_nonneg dist_nonneg)
  intro m hm
  rcases le_or_gt (m*r/2) (dist u.1 u.2) with hh|hh
  · exact .inl hh
  right
  have ht := dist_triangle p.1 u.1 p.2
  rw [dist_comm p.1 u.1] at ht
  rw [show κ/6*m=κ/3*(m/2) by ring]
  exact h.far hD hr hk u (by linarith only [ht,hm,hh,dist_triangle u.1 u.2 p.2])

theorem strip_coeff_kernel (hκ : 0 < κ) (hw : 0 < w) (hr : w ≤ r) (hu : r ≤ 1)
    (ht : 0 < t) (hl : w^2/32 ≤ t) (hh : t ≤ w^2/16)
    (hf : ‖Decay.weight (screeningDistanceWeight p.1 r κ) f‖ ≤ L)
    (hg : ‖Decay.weight (screeningDistanceWeight p.2 r κ) g‖ ≤ L) :
    let S := torusFourierHeat (L:=1) t ht.le
    ∃ K : PT → ℂ, StripKernel p r κ ((stripPulse hκ/w^2*L)^2) K ∧ K =ᵐ[ν₂] coeff (S f) (S g) := by
  intro S
  let V := coeff (S f) (S g)
  let Y := stripEnvelope p r (2*κ) ((stripPulse hκ/w^2*L)^2)
  have he : ∀ᵐ u ∂ν₂, ‖V u‖ ≤ Y u := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (strip_leg_decay hκ hw hr hu ht hl hh hf),Measure.quasiMeasurePreserving_snd.ae
      (strip_leg_decay hκ hw hr hu ht hl hh hg)] with u h₁ h₂
    unfold V coeff
    rw [norm_mul,norm_star]
    refine (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)).trans_eq ?_
    have he : Real.exp (taperLeg p.1 r κ u.1) * Real.exp (taperLeg p.2 r κ u.2) =
        Real.exp (-(2*κ/3 * ((dist u.1 p.1 + dist u.2 p.2)/r))) := by
      unfold taperLeg
      simp only [ContinuousMap.coe_mk,←Real.exp_add]
      congr 1
      ring
    unfold Y stripEnvelope
    rw [←he]
    ring
  let K := fun u => if ‖V u‖ ≤ Y u then V u else 0
  have hK : K =ᵐ[ν₂] V := he.mono (fun _ hz => if_pos hz)
  refine ⟨K,⟨(coeff_int _ _).congr hK.symm,?_⟩,hK⟩
  intro u
  unfold K
  split_ifs with h
  · exact h
  rw [norm_zero]
  unfold stripEnvelope
  positivity

end Gauge.Board
end Critical.Shield.Method.Vary
end
