import PaperAlignment.EarlierPanelLeg

/-! Bilinear absolute comparison in the weighted physical heat energy at two different endpoints. -/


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


local instance earlierDriftLegVol : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "PT" => UnitTorus × UnitTorus
local notation "Op" => UnitTorusOperator


open Tangent Tangent.Even Tangent.Even.Pieces
local notation "UV" => UnitTorusL2

theorem earlier_drift_leg {t r κ U V : ℝ} (ht : 0 < t)
    (hr : 0 < r) (hu : r ≤ 1) (hk : 0 < κ)
    {p q : UnitTorus}
    {f g : UV} (hf : LocalLeg ht f p r κ U) (hg : LocalLeg ht g q r κ V)
    (T : Op) :
    ‖⟪f,T g⟫_ℂ‖ ≤ (Real.exp κ)^2 * (U*V) * Real.sqrt (Shot.Thermal.energy ht T (taperLeg p r κ) (taperLeg q r κ)) := by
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

private theorem earlier_drift_price {T : Op} {a b : UV} {x y : ℝ} (ha : ‖a‖ ≤ x) (hb : ‖b‖ ≤ y) :
    ‖⟪a,T b⟫_ℂ‖ ≤ x*(‖T‖*y) :=
  (norm_inner_le_norm _ _).trans (mul_le_mul ha
    ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _)))
    (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem earlier_drift_perturb {r κ t L E U V : ℝ} (ht : 0 < t)
    (hr : 0 < r) (hu : r ≤ 1) (hk : 0 < κ)
    {p q : UnitTorus}
    {f g f' g' : UV} (hf : LocalLeg ht f' p r κ U) (hg : LocalLeg ht g' q r κ V)
    (hu' : U ≤ L) (hv' : V ≤ L)
    (h₁ : ‖f-f'‖ ≤ L*E) (h₂ : ‖g-g'‖ ≤ L*E) (hE : E ≤ 1)
    (T : Op) :
    ‖⟪f,T g⟫_ℂ‖ ≤
      (Real.exp κ)^2 * (U*V) * Real.sqrt (Shot.Thermal.energy ht T (taperLeg p r κ) (taperLeg q r κ)) +
      3*L^2*E*‖T‖ := by
  have ha := (leg_size ht hr hu hk hf).trans hu'
  have hb := (leg_size ht hr hu hk hg).trans hv'
  have hc : ‖g‖ ≤ 2*L := by
    have hh := (norm_add_le (g-g') g').trans (add_le_add h₂ hb)
    rw [sub_add_cancel] at hh
    exact hh.trans (by rw [two_mul]; exact add_le_add (mul_le_of_le_one_right ((norm_nonneg _).trans hb) hE) le_rfl)
  have he : ⟪f,T g⟫_ℂ =
      (⟪f',T g'⟫_ℂ + ⟪f',T (g-g')⟫_ℂ) + ⟪f-f',T g⟫_ℂ := by
    rw [map_sub,inner_sub_right,inner_sub_left]; abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (earlier_drift_leg ht hr hu hk hf hg T) (earlier_drift_price ha h₂)))
    (earlier_drift_price h₁ hc)).trans_eq ?_)
  ring

theorem ShellBill.earlier_drift_energy {p : PT} {L : ℝ} {a d : UV}
    (hr : 0 < r) (hu : r ≤ 1) (hk : 0 < κ)
    (hL : 0 < L) (hE : E ≤ 1) (hM : 0 < M) (hM' : M ≤ 1)
    (hf : ShellBill ht p.1 r κ L (L*E) a)
    (hg : ShellBill ht p.2 r κ L (L*E) g)
    (h₁ : ShellBill ht p.1 r κ (L*M) (L*E) (f-a))
    (h₂ : ShellBill ht p.2 r κ (L*M) (L*E) (g-d)) (T : Op) :
    ‖⟪f,T g⟫_ℂ - ⟪a,T d⟫_ℂ‖ ≤
      2*((Real.exp κ*L)^2 * Real.sqrt (Shot.Thermal.energy ht T (taperLeg p.1 r κ) (taperLeg p.2 r κ))*M +
        3*L^2*E*‖T‖) := by
  obtain ⟨_,ha,ha'⟩ := hf
  obtain ⟨_,hb,hb'⟩ := hg
  obtain ⟨_,hc,hc'⟩ := h₁
  obtain ⟨_,hd,hd'⟩ := h₂
  have hh := mul_le_of_le_one_right hL.le hM'
  have he := (norm_add_le _ _).trans (add_le_add
    (earlier_drift_perturb ht hr hu hk hc hb hh le_rfl hc' hb' hE T)
    (earlier_drift_perturb ht hr hu hk ha hd le_rfl hh ha' hd' hE T))
  rw [map_sub,inner_sub_left,inner_sub_right,sub_add_sub_cancel] at he
  exact he.trans_eq (by ring)

end Gauge.Board
end Critical.Shield.Method.Vary