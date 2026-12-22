import Critical.TangentSlotNearCool
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearChoiceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
namespace Room
open Shot Shot.Backheat



open RealAxis.HeatSymbol
local notation "H" => UnitTorusL2



open Alarm.Thermal

theorem trim_leg {r κ κ' D D' u : ℝ} {h : 0 < u} {x : UnitTorus} {f : H}
    (hr : 0 < r) (hu : r ≤ 1) (hk : κ' ≤ κ) (hD : D ≤ D')
    (hf : Board.LocalLeg h f x r κ D) :
    Board.LocalLeg h f x r κ' D' := by
  obtain ⟨v,hv,he⟩ := hf
  refine ⟨v,le_trans ?_ (hv.trans hD),he⟩
  apply MeasureTheory.Lp.norm_le_norm_of_ae_le
  filter_upwards [Shot.Thermal.weight_eval (screeningDistanceWeight x r κ') v,
    Shot.Thermal.weight_eval (screeningDistanceWeight x r κ) v] with y h₁ h₂
  rw [h₁,h₂]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  have he' : 0 ≤ screeningDistanceWeight x r 1 y :=
    le_trans (by positivity) (screeningDistanceWeight_bounds x y hr hu zero_le_one).1
  have hh (c : ℝ) : screeningDistanceWeight x r c y = c*screeningDistanceWeight x r 1 y := by
    simp only [screeningDistanceWeight,ContinuousMap.coe_mk]
    ring
  rw [hh κ',hh κ]
  exact mul_le_mul_of_nonneg_right hk he'

theorem chosen_legs (q : Plan β) :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {i l : ℕ} (hi : i ≤ s.grid.k) (hl : l ≤ s.grid.k)
      {u t : ℝ} (hu : u ∈ s.grid.arc i) (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t →
      let a := h.contact hl ht
      let b := h.contact hi hu
      4*b.S ≤ a.S →
      (∀ y z, Board.LocalLeg (warm_pos b.positive)
        (cooled a b y z) y (Real.exp t) κ (C/b.S^2)) ∧
      ∀ {x y : UnitTorus} {R : ℝ}, 0 ≤ R → dist x y ≤ R/240 →
      ∀ {z z' : ℕ → Ω},
      (∀ v : UnitTorusDomain, Screen.Supported v (testing (R/5) x) →
        s.potentialAt l w z (v:H) = s.potentialAt l w z' (v:H)) →
      Board.LocalLeg (warm_pos b.positive) (cooled a b y z - cooled a b y z')
        y (Real.exp t) κ (C/b.S^2*Real.exp (-(κ/3000*(R/Real.exp t)))) := by
  obtain ⟨C,κ,γ,hC,hκ,hγ,hp⟩ := twin_cooled q
  obtain ⟨D,η,hD,hη,hq⟩ := Shot.cooled_price q.beta (by unfold heatCost; positivity : 0 ≤ heatCost)
  let c := min κ (min γ η)
  refine ⟨C+D,c,by positivity,by unfold c;positivity,?_⟩
  intro Ω _ P W φ B A m s w h i l hi hl u t hu ht hs a b hba
  have hr := Real.exp_pos t
  have he : a.S = Real.exp t^2 := by change time (-t) = _;rw [time,neg_neg]
  constructor
  · intro y z
    have hg : Slender (-a.s) := by change Slender (-(-t));rwa [neg_neg]
    have hv : Decay.Prepared (a.b.V z) (Real.exp (-a.s)) heatCost := by
      change Decay.Prepared (a.b.V z) (Real.exp (-(-t))) heatCost
      rw [neg_neg]
      exact h.prior_prepared hl ht hr he z
    have hf := hq a b h.cube rfl rfl hg hba z hv y
    rw [show -a.s = t from neg_neg _] at hf
    exact trim_leg hr hs.1 ((min_le_right _ _).trans (min_le_right _ _))
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left hC) (sq_nonneg _)) hf
  intro x y R hR hx z z' hz
  refine trim_leg hr hs.1 (min_le_left _ _) ?_ (hp h hi hl hu ht hs hR hx hz hba)
  rw [mul_div_right_comm]
  have hc : c/3000 ≤ γ := by
    have hcc : c ≤ γ := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  exact mul_le_mul (div_le_div_of_nonneg_right (le_add_of_nonneg_right hD) (sq_nonneg _))
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hc (by positivity))))
    (by positivity) (by positivity)

end Room
end Gauge
end Critical.Shield.Method.Vary
