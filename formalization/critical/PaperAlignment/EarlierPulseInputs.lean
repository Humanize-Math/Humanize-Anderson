import PaperAlignment.EarlierTwinPotential
import PaperAlignment.EarlierSample

/-! Raw replacement gives both column and form comparison with constants independent of the observation radius. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)

local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open RealAxis.HeatSymbol


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R M γ : ℝ} {f : UnitTorusDomain}

open Alarm.OffBall.Collar



open Tangent Tangent.Cylindrical Tangent.Even.Pieces
variable [StandardBorelSpace Ω]

theorem earlier_raw_inputs (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles) :
    ∃ D C γ : ℝ, 1 ≤ D ∧ 0 < C ∧ 0 < γ ∧ ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc j),
      Alarm.Thermal.Slender t →
      ∀ {x : UnitTorus} {R U : ℝ}, D*Real.exp t ≤ R →
      R + m.padding φ h.data.i s.grid j ≤ U →
      let a := h.contact hj.le ht
      let F := C*Real.exp (-(γ*(R/Real.exp t)))/a.S
      ∀ᵐ p ∂twins W (testing U x),
        Board.EarlierOn x R (a.b.V p.2-a.b.V p.1) F ∧
        ∀ y, dist x y ≤ R/240 →
          ‖a.G p.2 (normalPulse a y) - a.G p.1 (normalPulse a y)‖ ≤ F := by
  obtain ⟨D,L,θ,hD,hL,hθ,hf⟩ := matched_forms W φ m B hp
  obtain ⟨C,δ,hC,hδ,hg⟩ := drift_twin_columns q
  let γ := min θ δ
  let K := L + 2*C*(1+L)
  have hk : 0 < K := by unfold K; positivity
  have hk' : L ≤ K := le_add_of_nonneg_right (by positivity)
  have hγ : 0 < γ := by unfold γ; positivity
  refine ⟨D,K,γ,hD,hk,hγ,?_⟩
  filter_upwards [hf] with A he s w h j hj t ht hs x R U hR hu a F
  have hr := Real.exp_pos t
  have hr' := (mul_pos (zero_lt_one.trans_le hD) hr).trans_le hR
  have ha := a.positive
  have hb := a.base_pos
  have ht' : a.S = (Real.exp t)^2 := by change time (-t) = _;rw [time,neg_neg]
  have h₀ : a.S ≤ 1 := ht'.trans_le (pow_le_one₀ hr.le hs.1)
  have h₁ : a.base⁻¹ ≤ 2/a.S := by
    rw [le_div_iff₀ ha, inv_mul_le_iff₀ hb, mul_comm]
    exact Tangent.Reading.base_lower a h₀
  let η := R/Real.exp t
  have hη : 0 ≤ η := div_nonneg hr'.le hr.le
  let E := Real.exp (-(γ*η))
  have hl : Real.exp (-(θ*η)) ≤ E :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hη))
  have hd : Real.exp (-(δ*η)) ≤ E :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hη))
  filter_upwards [h.twin_region hj x hu] with p hm
  have hv := he h hj ht hR hm
  constructor
  · intro f hc
    exact (hv f hc).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul hk' hl (Real.exp_pos _).le hk.le) ha.le) (norm_nonneg _))
  intro y hy
  let J := L*Real.exp (-(θ*η))
  have hj' : 0 ≤ J := by unfold J; positivity
  have hc : ∀ u : UnitTorusDomain, Screen.Supported u (testing (R/5) x) →
      (Real.exp t)^2*‖s.potentialAt j w p.2 (u:H)-s.potentialAt j w p.1 (u:H)‖ ≤ J*‖(u:H)‖ := by
    intro u hU
    have hh := hv u hU
    rw [h.potential,h.potential,← ht']
    rw [ContinuousLinearMap.sub_apply] at hh
    exact (mul_le_mul_of_nonneg_left hh ha.le).trans_eq (by
      change a.S*(J/a.S*‖(u:H)‖) = _
      field_simp)
  have h₂ := hg h hj.le ht hs hr'.le hy hj' hc (warm_pos a.positive) rfl
  rw [normalPulse,map_smul,map_smul,←smul_sub,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have he' : Real.exp (-(δ*η))+J ≤ (1+L)*E := by
    rw [add_mul,one_mul]
    exact add_le_add hd (mul_le_mul_of_nonneg_left hl hL.le)
  refine (mul_le_mul h₁ (h₂.trans (mul_le_mul_of_nonneg_left he' hC.le))
    (norm_nonneg _) (by positivity)).trans ?_
  have hh : 2*C*(1+L) ≤ K := le_add_of_nonneg_left hL.le
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (show 0 ≤ E from (Real.exp_pos _).le)) ha.le)
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary