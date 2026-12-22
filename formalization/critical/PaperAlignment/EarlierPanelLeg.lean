import PaperAlignment.EarlierPanelMass

/-! The two endpoints may have distinct centers. Their exponential weight costs only the volume of a pair of physical cells. -/


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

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


local instance earlierPanelLegVol : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "PT" => UnitTorus × UnitTorus
local notation "Op" => UnitTorusOperator


open Tangent Tangent.Even Tangent.Even.Pieces
local notation "UV" => UnitTorusL2

theorem earlier_leg_pair {t r κ L : ℝ} (ht : 0 < t)
    (hr : 0 < r) (hu : r ≤ 1) (hk : 0 < κ)
    {p q : UnitTorus}
    {f g : UV} (hf : LocalLeg ht f p r κ L) (hg : LocalLeg ht g q r κ L)
    (T : Op) :
    ‖⟪f,T g⟫_ℂ‖ ≤ (Real.exp κ*L)^2 * Real.sqrt (Shot.Thermal.energy ht T (taperLeg p r κ) (taperLeg q r κ)) := by
  obtain ⟨u,hf,rfl⟩ := hf
  obtain ⟨v,hg,rfl⟩ := hg
  let a := taperLeg p r κ
  let b := taperLeg q r κ
  have he (c : C(UnitTorus,ℝ)) (f : UV) : Decay.weight c (Decay.weight (-c) f) = f := by
    simpa only [neg_neg] using weight_cancel (-c) f
  have hh := weighted_pair ht T a b (Decay.weight (-a) u) (Decay.weight (-b) v)
  dsimp only at hh
  rw [he,he] at hh
  have h₁ := (leg_center hr hu hk (show dist p p ≤ r by simpa using hr.le) u).trans
    (mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le)
  have h₂ := (leg_center hr hu hk (show dist q q ≤ r by simpa using hr.le) v).trans
    (mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le)
  refine hh.trans ((mul_le_mul h₁
    (mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg _)) (by positivity)
    ((norm_nonneg _).trans h₁)).trans_eq ?_)
  unfold a b
  ring

private theorem earlier_perturb_price {T : Op} {a b : UV} {x y : ℝ} (ha : ‖a‖ ≤ x) (hb : ‖b‖ ≤ y) :
    ‖⟪a,T b⟫_ℂ‖ ≤ x*(‖T‖*y) :=
  (norm_inner_le_norm _ _).trans (mul_le_mul ha
    ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _)))
    (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem earlier_leg_perturb {r κ t L E : ℝ} (ht : 0 < t)
    (hr : 0 < r) (hu : r ≤ 1) (hk : 0 < κ)
    {p q : UnitTorus}
    {f g f' g' : UV} (hf : LocalLeg ht f' p r κ L) (hg : LocalLeg ht g' q r κ L)
    (h₁ : ‖f-f'‖ ≤ L*E) (h₂ : ‖g-g'‖ ≤ L*E) (hE : E ≤ 1)
    (T : Op) :
    ‖⟪f,T g⟫_ℂ‖ ≤
      (Real.exp κ*L)^2 * Real.sqrt (Shot.Thermal.energy ht T (taperLeg p r κ) (taperLeg q r κ)) +
      3*L^2*E*‖T‖ := by
  have ha := leg_size ht hr hu hk hf
  have hb := leg_size ht hr hu hk hg
  have hc : ‖g‖ ≤ 2*L := by
    have hh := (norm_add_le (g-g') g').trans (add_le_add h₂ hb)
    rw [sub_add_cancel] at hh
    exact hh.trans (by rw [two_mul]; exact add_le_add (mul_le_of_le_one_right ((norm_nonneg _).trans hb) hE) le_rfl)
  have he : ⟪f,T g⟫_ℂ =
      (⟪f',T g'⟫_ℂ + ⟪f',T (g-g')⟫_ℂ) + ⟪f-f',T g⟫_ℂ := by
    rw [map_sub,inner_sub_right,inner_sub_left]; abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (earlier_leg_pair ht hr hu hk hf hg T) (earlier_perturb_price ha h₂)))
    (earlier_perturb_price h₁ hc)).trans_eq ?_)
  ring

theorem earlier_report_tapered {t : ℝ} (ht : 0 < t) (T : Op) (x : PT)
    (r κ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    tapered (ν₂) (earlierPairFee x r κ) (fun u => ‖Reading.report ht T u‖ / σ) =
      (t^3/σ) * Real.sqrt (Shot.Thermal.energy (Shot.warm_pos ht) T (taperLeg x.1 r κ) (taperLeg x.2 r κ)) := by
  have he (p : PT) :
      ‖‖Reading.report ht T p‖/σ‖ = t^3/σ * ‖physicalHeatSmoothedKernel (Shot.warm_pos ht) T p‖ := by
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hσ.le)]
    unfold Reading.report
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg ht.le 3),div_mul_eq_mul_div]
  unfold tapered
  simp_rw [he,mul_pow, mul_left_comm (earlierPairFee x r κ _) ((t^3/σ)^2)]
  rw [integral_const_mul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  rfl

end Gauge.Board
end Critical.Shield.Method.Vary