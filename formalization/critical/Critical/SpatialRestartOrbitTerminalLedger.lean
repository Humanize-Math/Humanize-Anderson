import Critical.AnnulusFreeLedger

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass RealAxis Filter PAM4D
open scoped ENNReal FixedMass
local instance movingLedgerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance movingLedgerVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n L : ℕ} [NeZero n] {N θ ℓ C R g d₀ m ε : ℝ} {x : UnitTorus}
local notation "S" => UnitTorus × UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)
local notation "K" => UnitTorusOperator
local notation "W" => C*Real.log N/n

variable {r : Regions UnitTorus μ} {hm : 4*L ≤ n} {v : View n N θ} {y : S}
    {Z : UnitTorus → Cell n → Ω → ℝ} {Y : UnitTorus → Cell n → Ω → ℝ}
    {h : UnitTorus → Cell n → E} {T : UnitTorus → Cell n → Ω → E}
    {F : Ω → K} {D : Ω → E →L[ℝ] K} {s : Set Ω} {c H : ℝ}

theorem Checks.spin (p : Checks r C R g d₀ m H c hm v y Y Z h T F D s)
    (hp : Price N θ C) (hw : (2:ℝ)*L ≤ N^(θ/2)) (hd : Displaces N θ C)
    (hl : Clearance N θ C n L) (hr : 0 ≤ R) (hd₀ : d₀ ≠ 0)
    (hs : ∀ (k : Step L) (u : UnitTorus), L/(n:ℝ) ≤ dist u (u + displacement n k))
    {U : UnitTorus → Ω → E}
    (heq : ∀ x, U x =ᵐ[μ] schedule hm Y Z h T d₀ c x)
    (hf : ∀ᵐ z ∂μ.restrict s, Integrable (fun x => U x z) volume)
    (hv : AEMeasurable (fun p : UnitTorus × Ω =>
        ‖v.touch y (F p.2 + D p.2 (U p.1 p.2))‖) ((σ).prod (μ.restrict s))) :
    eLpNorm (fun z => v.touch y (F z + ∫ x, D z (U x z)))
      128 (μ.restrict s) ≤ ENNReal.ofReal
      ((N^θ)^(1/8:ℝ) * ((N^θ)⁻¹*R + |m|/g) + H) := by
  let G (x : UnitTorus) (z : Ω) := v.touch y (F z + D z (U x z))
  refine average_price (F:=G) hv ?_ ?_
  · filter_upwards [hf] with z hz
    have hi := (D z).integrable_comp hz
    unfold G
    have he := (v.touch y).integral_comp_comm ((integrable_const (F z)).add hi)
    simp only [Pi.add_apply] at he
    rw [he,integral_add (integrable_const _) hi,integral_const]
    simp
  filter_upwards [p] with x hx
  obtain ⟨b,hb,ht,he,⟨a⟩⟩ := hx
  have ha := a.bill hp hw hd hl hr hd₀ hs
  have hh : 0 < 2+4*v.envelope := by linarith only [v.envelope_nn]
  rw [mul_div_cancel₀ H hh.ne'] at ha
  simp only [hb,ht,he,whirl_scale] at ha
  refine le_trans (eLpNorm_congr_ae ?_).le ha
  filter_upwards [ae_restrict_of_ae (heq x)] with z hz
  change v.touch y (F z + D z (U x z)) = _
  rw [hz]
  rfl

end Critical.Tangent.FreeSum
