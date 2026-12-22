import PaperAlignment.PowerMicroRefresh
import Critical.AnnulusPowerSupply
import Critical.AnnulusPowerBase

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro

open Spatial Board Board.Green Tangent.Even.Pieces
local notation "Pair" => (ℕ → Ω) × (ℕ → Ω)
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem micro_transfer_cost (C D : ℝ) :
    ∀ᶠ A in atTop, C / A^12 * Real.sqrt (D*A) ≤ A^(-1/8:ℝ)/2 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*(C*Real.sqrt D))] with A ha hu
  have hp := zero_lt_one.trans_le ha
  have hs : Real.sqrt A ≤ A := Real.sqrt_le_iff.mpr ⟨hp.le,by nlinarith only [ha]⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ha
    (by norm_num : (-1:ℝ) ≤ -1/8)) (show (0:ℝ) ≤ (2:ℝ)⁻¹ by norm_num) |>.trans_eq
    (div_eq_mul_inv _ _).symm)
  rw [Real.rpow_neg_one,Real.sqrt_mul' _ hp.le,div_mul_eq_mul_div,← mul_assoc,← one_div,← div_eq_mul_inv,div_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have he := mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg A)
  have he' := mul_le_mul_of_nonneg_right (he.trans (mul_le_mul_of_nonneg_left hs hp.le)) hp.le
  linarith only [he',pow_le_pow_right₀ ha (by decide : (3:ℕ) ≤ 12)]

theorem micro_exp_cost (d : Spatial.Deep.Depth) (ha : 1 ≤ A) :
    Real.exp (-(8*d.val)*A) + (Real.exp (-8*(d.val*A)) + Real.exp (-8*(d.val*A))) ≤
      Real.exp (-d.val*A) := by
  have he : 3 ≤ Real.exp (7*(d.val*A)) := by
    linarith only [Real.add_one_le_exp (7*(d.val*A)),ha,mul_le_mul_of_nonneg_right d.property (zero_le_one.trans ha)]
  rw [show -(8*d.val)*A = -8*(d.val*A) by ring,
      show -d.val*A = 7*(d.val*A) + -8*(d.val*A) by ring,Real.exp_add]
  linarith only [mul_le_mul_of_nonneg_right he (Real.exp_pos (-8*(d.val*A))).le]

variable [HeatRatio] [StandardBorelSpace Ω] [Nonempty Ω]
theorem micro_transfer (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (d : Spatial.Deep.Depth) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State} (h : s.Room (-A,x,0)) {k : ℕ} {t : ℝ}
      (hk : k < s.grid.k) (ht : t ∈ s.grid.arc k), t ≤ 0 → Real.exp t^2 ≤ A^28*s.startTime →
      (∃ F : Set (ℕ → Ω), MeasurableSet F ∧ (ν₀).real F ≤ Real.exp (-8*(d.val*A)) ∧
        ∀ z ∉ F, PowerArc16 (h.contact hk.le ht) z (A^(1:ℝ)) (ratioConst+1)) →
      ∀ (y : UnitTorus) {ρ : ℝ}, 0 < ρ → ρ ≤ Real.exp t/A^20 →
      ∃ E : Set Pair, MeasurableSet E ∧ (insideRefresh W y ρ).real E ≤ Real.exp (-d.val*A) ∧
        ∀ᵐ z ∂insideRefresh W y ρ, z ∉ E → h.Quiet k 28 y z.1 → h.Quiet k 28 y z.2 →
        ∀ p : UnitTorus × UnitTorus, let b := h.contact hk.le ht
        entrySizeRatio b p (Real.exp t) z.1 ≤ entrySizeRatio b p (Real.exp t) z.2 + A^(-1/8:ℝ)/2 := by
  have hQ := Spatial.Deep.depth_pos d
  filter_upwards [eventually_ge_atTop (8*m.dependency),eventually_ge_atTop (8*m.d.φ.radius),
    eventually_ge_atTop (bufferPrice m φ B),eventually_ge_atTop (1:ℝ),
    micro_transfer_cost (8*Real.sqrt (budget φ (8*d.val))) ((ratioConst/β)^2+1)]
    with A hd hφ hp ha hc s x h k t hk ht hu hτ hcol y ρ hρ hr
  obtain ⟨F,hF,hc₁,hf⟩ := hcol
  obtain ⟨E,hE,hc₂,he⟩ := micro_refresh h hk ht hu hd hφ hp hρ hr hτ
    (by positivity : 0 < 8*d.val) y
  let V := Metric.closedBall y ρ
  letI : IsProbabilityMeasure (insideRefresh W y ρ) := by unfold insideRefresh;infer_instance
  refine ⟨E ∪ (Prod.fst ⁻¹' F ∪ Prod.snd ⁻¹' F),
    hE.union ((measurable_fst hF).union (measurable_snd hF)),?_,?_⟩
  · have hh := Twin.both_exceptions (μ:=ν₀) (rawInfo W Vᶜ).le hF
    exact (measureReal_union_le _ _).trans ((add_le_add hc₂ (hh.trans (add_le_add hc₁ hc₁))).trans
      (micro_exp_cost d ha))
  have hg (z : ℕ → Ω) (hz : z ∉ F) : PowerArc16 (h.contact hk.le ht) z A ratioConst := by
    have hh := hf z hz
    rw [Real.rpow_one] at hh
    exact fun f h₀ => hh f (h₀.trans (le_add_of_nonneg_right zero_le_one))
  filter_upwards [he] with z hz hv h₁ h₂ p
  exact (hz (fun h => hv (.inl h)) h₁ h₂ ha (hg _ (fun h => hv (.inr (.inl h))))
    (hg _ (fun h => hv (.inr (.inr h)))) p).trans (add_le_add le_rfl hc)

end Critical.Shield.Method.Vary.Gauge.Room
end
