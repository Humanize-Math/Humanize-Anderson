import PaperAlignment.PowerLensReview
import Critical.AnnulusFreeLedger
import Critical.AnnulusFreeFitted

noncomputable section

namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass RealAxis Filter PAM4D
open scoped ENNReal FixedMass
local instance lensLedgerwhirlLedgerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance lensLedgerwhirlLedgerVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 890000
set_option Elab.async false

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n L : ℕ} [NeZero n] {N θ ℓ C R g d₀ m ε : ℝ} {x : UnitTorus}
local notation "S" => UnitTorus × UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)
local notation "U" => patch (1/(n:ℝ)) ℓ 0
local notation "K" => UnitTorusOperator
local notation "W" => C*Real.log N/n

variable {r : Regions UnitTorus μ} {hm : 4*L ≤ n} {v : View n N θ} {ℒ : Lens v} {y : S}
    {Z : UnitTorus → Cell n → Ω → ℝ} {Y : UnitTorus → Cell n → Ω → ℝ}
    {h : UnitTorus → Cell n → E} {T : UnitTorus → Cell n → Ω → E}
    {F : Ω → K} {D : Ω → E →L[ℝ] K} {s : Set Ω} {c H : ℝ}
def LensChecks (r : Regions UnitTorus μ) (C R g d₀ m H c : ℝ)
    (hm : 4*L ≤ n) {v : View n N θ} (ℒ : Lens v) (y : S)
    (Y Z : UnitTorus → Cell n → Ω → ℝ)
    (h : UnitTorus → Cell n → E) (T : UnitTorus → Cell n → Ω → E)
    (F : Ω → K) (D : Ω → E →L[ℝ] K) (s : Set Ω) : Prop :=
  ∀ᵐ x ∂σ, ∃ b : Response μ n E, b.Y = (fun i z => c * Y x i z) ∧
    b.primitive = (fun i z => c • T x i z) ∧ b.basis = h x ∧
    Nonempty (LensInspection r x C R g d₀ m (H/(2+4*v.envelope)) hm ℒ y (Z x) b F D s)

theorem LensChecks.test (p : LensChecks r C R g d₀ m H c hm ℒ y Y Z h T F D s)
    (hp : Price N θ C) (hw : (2:ℝ)*L ≤ N^(θ/2)) (hd : Displaces N θ C)
    (hl : Clearance N θ C n L) (hr : 0 ≤ R) (hd₀ : d₀ ≠ 0)
    (hs : ∀ (k : Step L) (u : UnitTorus), L/(n:ℝ) ≤ dist u (u + displacement n k))
    (hf : ∀ᵐ z ∂μ.restrict s, Integrable (fun x => schedule hm Y Z h T d₀ c x z) volume)
    (hv : AEMeasurable (fun p : UnitTorus × Ω =>
        ‖ℒ.touch y (F p.2 + D p.2 (schedule hm Y Z h T d₀ c p.1 p.2))‖) ((σ).prod (μ.restrict s))) :
    eLpNorm (fun z => ℒ.touch y (F z + ∫ x, D z (schedule hm Y Z h T d₀ c x z)))
      128 (μ.restrict s) ≤ ENNReal.ofReal
      ((N^θ)^(1/8:ℝ) * ((N^θ)⁻¹*R + |m|/g) + H) := by
  let G (x : UnitTorus) (z : Ω) := ℒ.touch y (F z + D z (schedule hm Y Z h T d₀ c x z))
  refine average_price (F:=G) hv ?_ ?_
  · filter_upwards [hf] with z hz
    have hi := (D z).integrable_comp hz
    unfold G
    have he := (ℒ.touch y).integral_comp_comm ((integrable_const (F z)).add hi)
    simp only [Pi.add_apply] at he
    rw [he,integral_add (integrable_const _) hi,integral_const]
    simp
  filter_upwards [p] with x hx
  obtain ⟨b,hb,ht,he,⟨a⟩⟩ := hx
  have ha := a.bill hp hw hd hl hr hd₀ hs
  have hh : 0 < 2+4*v.envelope := by linarith only [v.envelope_nn]
  rw [mul_div_cancel₀ H hh.ne'] at ha
  simp only [hb,ht,he,whirl_scale] at ha
  exact ha


end Critical.Tangent.FreeSum

namespace Critical.Tangent.FreeSum
open Cylindrical.Channel
open MeasureTheory Metric FixedMass PAM4D
open scoped ENNReal FixedMass
local instance lensLedgerwhirlFocusedFieldInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance lensLedgerwhirlFocusedFieldVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 890000
set_option Elab.async false

variable {Ω : Type*} {l : ℕ}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n L : ℕ} [NeZero n] {N θ ℓ C R g d₀ m ε : ℝ} {x : UnitTorus}
local notation "S" => UnitTorus × UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "K" => UnitTorusOperator
local notation "π₀" => Measure.prod (σ) (σ)
variable {r : Regions UnitTorus μ} {hm : 4*L ≤ n} {v : View n N θ}
    {Z : Cell n → Ω → ℝ} {b : Response μ n (Directions l)}
    {cap H : ℝ} {F : Ω → K} {D : Ω → (Directions l) →L[ℝ] K} {s : Set Ω}

variable {G T : Ω → K} {P X : Ω → ℝ} {U : Ω → (Directions l) →L[ℝ] ℝ}


variable {H₀ : Set Ω}

def Fitted.lensData (d : Fitted r H₀ x C R g d₀ ε cap H hm v Z b F D s G T) (ℒ : Lens v) (y : S)
    (h : b.Screened r H₀ x (C*Real.log N/n)) (hk : 0 ≤ cap) (hg : 0 < g)
    (hq : colours (depth N C)^2 ≤ allowance N θ)
    (hw : 2*(C*Real.log N/n) ≤ (depth N C:ℝ)/n)
    (hp : Price N θ C) (hlarge : 4096 ≤ allowance N θ) (hr₀ : 0 ≤ R)
    (hP : ∀ z, P z = View.constantEntry (G z))
    (hX : ∀ z, X z = View.constantEntry (T z))
    (hU : ∀ z V, U z V = View.constantEntry (D z V))
    (hrow : Row r.completed x (C*Real.log N/n) (allowance N θ*R/8) b.Y)
    (Y : Cell n → Ω → ℝ)
    (hy : Row r.completed x (C*Real.log N/n) (allowance N θ*R/8) Y)
    (ht : ∀ i, eLpNorm (fun z => Y i z - b.Y i z) 2 μ ≤ ENNReal.ofReal ((N^θ)⁻¹*R))
    (hcell : ∀ i, Measurable (fun z => v.cellMean d.ℓ x (F z) i) →
      Bill (μ.restrict s) (fun z => v.cellMean d.ℓ x (F z) i - Y i z) (ε/8))
    (hcenter : Integrable X μ ∧ ∫ z, X z ∂μ = 0)
    (he : ∀ k, v.a.ω (-k) = v.a.ω k)
    (hr : ∀ᵐ z ∂μ.restrict s,
      Seed.PreservesReal (F z + D z (whirl hm b.Y Z b.basis b.primitive d₀ z))) :
    LensSliceData r.completed x C R g d₀ ε cap H hm ℒ y Z b F D s P X U := by
  let grad := fun t => Response.focused μ r H₀ x (C*Real.log N/n) (cap/8*g) (d.pointSource t)
  have hw₀ := (le_mul_of_one_le_left (show 0 ≤ C*Real.log N/n from
    div_nonneg hp.radius (by positivity)) (by norm_num : (1:ℝ) ≤ 2)).trans hw
  let core := (h.base d.actual (div_nonneg hk (by norm_num)) hg hq hw₀).inflate hk
  have hfull : ApproxSlices (μ.restrict s) v x d.ℓ ε F d.field Y :=
    ⟨d.ordinary.measured,d.ordinary.joint,d.ordinary.integrable,
      fun i => hcell i ((d.ordinary.measured i).stronglyMeasurable.integral_prod_left.measurable),
      d.ordinary.point⟩
  have ordinary := hfull.install d.spread hy.centered.measured
  have applied := Response.approx_action d.spread
    (d.localGradient.integrable (ℓ:=d.ℓ) (fun _ => Response.focused_small hk hg)) d.applied
  refine ⟨aperture n (C*Real.log N/n), Subtype.val, core,
    d.ℓ,d.width,d.spread,balance d.ℓ d.field Y,Response.balanceForm d.ℓ grad b.D,
    balance_row d.row hy d.spread d.ordinary.joint d.localField,
    h.balanced core hk d.actual d.spread d.localGradient,
    d.constant.derivative (P:=fun i _ => b.basis i) hU (fun _ => rfl),
   d.paired.derivative hU (fun _ => rfl),d.patches.coefficient h.sub hX hP hcenter
      (fun i => ⟨(hrow.centered.mem i).integrable (by norm_num),hrow.centered.mean i⟩),
    Y,hy.lensClipped hrow ht ℒ y hp hr₀ hlarge hq hw,ordinary,applied,
   hr.mono (fun _ hz => ℒ.no_imaginary he _ _ _ hz),ℒ.remote_bill d.remote ?_ hr y⟩
  simp only [View.kernel,physicalHeatSmoothedKernel,ContinuousLinearMap.add_apply,
    inner_add_right,Complex.add_re]
  exact ordinary.kernel_meas.add applied.kernel_meas


end Critical.Tangent.FreeSum

end
