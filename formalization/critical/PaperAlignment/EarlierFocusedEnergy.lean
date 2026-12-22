import PaperAlignment.EarlierDriftEnergy
import PaperAlignment.EarlierFocusedNorm

/-! Charges for a returned decision probe in terms of actual old report energies. -/
/-! Two-centre weighted energy controls the price of changing both earlier heat columns. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedEnergyUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1290000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
namespace Board
open Shot Shot.Backheat Room Shot.Thermal
open Even Even.Pieces
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
local notation "UV" => UnitTorusL2
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
variable {b : Contact (ℕ → Ω) β} {t r κ γ : ℝ} {x : UnitTorus} {f f' : UV}

theorem earlier_focused_energy (ha : 0 < t) (hr : 0 < r) (hu : r ≤ 1) (hk : 0 < κ)
    (hγ : 0 < γ)
    (h : ShellBill (warm_pos b.positive) x r κ (L*A^3/b.S^2)
      (L*A^3/b.S^2*Real.exp (-(γ*A^2))) f) :
    ∀ (T : Op) {σ : ℝ}, 0 < σ →
    let W := tapered (ν₂) (earlierPairFee (x,x) r κ)
      (fun u => ‖Reading.report b.positive T u‖ / σ)
    ‖((t^3*b.base^2:ℝ):ℂ)*⟪f,T f⟫_ℂ‖ ≤ σ * (pulsePrice t b.S (L*A^2) A κ *
      W) + pulseLoss t b.S (L*A^2) A γ * (b.S*‖T‖) := by
  intro T σ hσ W
  have hb := b.positive
  have he : Real.exp (-(γ*A^2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hγ.le (sq_nonneg _)))
  obtain ⟨g,hg,hv⟩ := h
  rw [show L*A^3 = L*A^2*A by ring] at hg hv
  have hh := earlier_leg_perturb (warm_pos b.positive) hr hu hk hg hg hv hv he T
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ t^3*b.base^2 by positivity)]
  refine (mul_le_mul_of_nonneg_left hh (mul_nonneg (pow_nonneg ha.le 3)
    (sq_nonneg _))).trans ((leg_price ha hb hσ (Shot.Tariff.right b)
      (Real.sqrt_nonneg _) (norm_nonneg _) (Real.exp_pos _).le (earlier_report_tapered hb T (x,x)
        r κ hσ)
      (show b.S*‖T‖ ≤ σ*((b.S*‖T‖)/σ) by rw [mul_div_cancel₀ _ hσ.ne'])).trans_eq ?_)
  unfold pulsePrice pulseLoss W
  rw [mul_add,mul_left_comm σ (_*Real.exp _) (_/σ),mul_div_cancel₀ _ hσ.ne']

theorem earlier_focused_energy_change {δ : ℝ} (ha : 0 < t) (hr : 0 < r) (hu : r ≤ 1)
    (hk : 0 < κ) (hγ : 0 < γ) (hL : 0 < L) (hA : 0 < A) (hδ : 0 < δ) (he' : δ ≤ 1)
    (h : ShellBill (warm_pos b.positive) x r κ (L*A^3/b.S^2)
      (L*A^3/b.S^2*Real.exp (-(γ*A^2))) f)
    (h' : ShellBill (warm_pos b.positive) x r κ (L*A^3/b.S^2)
      (L*A^3/b.S^2*Real.exp (-(γ*A^2))) f')
    (hd : ShellBill (warm_pos b.positive) x r κ (L*A^3/b.S^2*δ)
      (L*A^3/b.S^2*Real.exp (-(γ*A^2))) (f-f')) :
    ∀ (T : Op) {σ : ℝ}, 0 < σ →
    let W := tapered (ν₂) (earlierPairFee (x,x) r κ)
      (fun u => ‖Reading.report b.positive T u‖ / σ)
    ‖((t^3*b.base^2:ℝ):ℂ)*⟪f,T f⟫_ℂ - ((t^3*b.base^2:ℝ):ℂ)*⟪f',T f'⟫_ℂ‖ ≤
      2*(σ * (pulsePrice t b.S (L*A^2) A κ *
        (W*δ)) + pulseLoss t b.S (L*A^2) A γ * (b.S*‖T‖)) := by
  intro T σ hσ W
  have hb := b.positive
  have ht := Shot.Tariff.right b
  have he : Real.exp (-(γ*A^2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hh := ShellBill.earlier_drift_energy (p:=(x,x)) hr hu hk
    (by positivity : 0 < L*A^3/b.S^2) he hδ he' h' h hd hd T
  have ht₀ := Shot.warm_pos b.positive
  let V := Real.sqrt (Shot.Thermal.energy ht₀ T
    (taperLeg x r κ) (taperLeg x r κ))
  have hW : W*δ = (b.S^3/σ)*(V*δ) := by
    unfold W
    rw [earlier_report_tapered _ T (x,x) _ _ hσ,mul_assoc]
  have hδ₁ := hδ.le
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hp := leg_price (L:=L*A^2) (κ:=κ) (A:=A) ha hb hσ ht (mul_nonneg hV hδ₁)
    (norm_nonneg T) (Real.exp_pos (-(γ*A^2))).le hW
    (show b.S*‖T‖ ≤ σ*((b.S*‖T‖)/σ) by rw [mul_div_cancel₀ _ hσ.ne'])
  have hh' : ‖⟪f,T (f)⟫_ℂ - ⟪f',T (f')⟫_ℂ‖ ≤
      2*((Real.exp κ*(L*A^3/b.S^2))^2*V*δ +
        3*(L*A^3/b.S^2)^2*Real.exp (-(γ*A^2))*‖T‖) := hh
  have ht₂ := mul_le_mul_of_nonneg_left hh' (show 0 ≤ t^3*b.base^2 by positivity)
  rw [show L*A^3 = L*A^2*A by ring,mul_assoc _ V δ,
    mul_left_comm (t^3*b.base^2) 2] at ht₂
  rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (show 0 ≤ t^3*b.base^2 by positivity)]
  refine ht₂.trans (mul_le_mul_of_nonneg_left (hp.trans_eq ?_) (by norm_num))
  unfold pulsePrice pulseLoss
  rw [mul_add,mul_left_comm σ (_*Real.exp _) (_/σ),mul_div_cancel₀ _ hσ.ne']


end Board
end Gauge
end Critical.Shield.Method.Vary