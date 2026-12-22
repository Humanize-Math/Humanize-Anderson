import PaperAlignment.EarlierPanelRMS

/-! Separation passes through a random earlier kernel by using half the exponential weight in the two-endpoint square integral. -/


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


local instance earlierPanelDecayVol : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "PT" => UnitTorus × UnitTorus
local notation "Op" => UnitTorusOperator


open Tangent.Even Tangent.Even.Pieces


def earlierHalfLeg (p : PT) (r κ : ℝ) (u : PT) :=
  Real.exp (-(κ/3*((dist u.1 p.1 + dist u.2 p.2)/r)))

theorem earlier_half_identity (p u : PT) (r κ : ℝ) :
    earlierPairFee p r (κ/2) u * earlierHalfLeg p r κ u ^ 2 = earlierPairFee p r κ u := by
  unfold earlierPairFee earlierHalfLeg taperLeg
  simp only [ContinuousMap.coe_mk,sq,←Real.exp_add]
  congr 1
  ring

theorem earlier_pair_separation {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : PT → Ω → ℝ} (hy : Measurable (Function.uncurry Y)) {a : ℝ}
    (hb : ∀ u, Bound μ 128 (Y u) a)
    (p : PT) (hr : 0 < r) (hk : 0 < κ)
    {m₀ : ℝ} (hd : m₀*r ≤ dist p.1 p.2)
    (hv : 1 ≤ m₀ → ∀ u : PT, m₀*r/2 ≤ dist u.1 u.2 →
      Bound μ 128 (Y u) (Real.exp (-(κ/6*(m₀-1)))*a)) :
    Bound μ 128 (fun z => tapered ν₂ (earlierPairFee p r κ) (fun t => Y t z))
      (radialCost (half_pos hk)*r^4*(Real.exp (-(κ/6*(m₀-1)))*a)) := by
  let V (u : PT) (z : Ω) := earlierHalfLeg p r κ u * Y u z
  have hc : Continuous (earlierHalfLeg p r κ) := by unfold earlierHalfLeg; fun_prop
  have hm : Measurable (Function.uncurry V) :=
    (hc.measurable.comp measurable_fst).mul hy
  have ha := (hb (0,0)).pos
  have he (z : Ω) : tapered ν₂ (earlierPairFee p r κ) (fun t => Y t z) =
      tapered ν₂ (earlierPairFee p r (κ/2)) (fun t => V t z) := by
    unfold tapered V
    have h₀ (u) : 0 ≤ earlierHalfLeg p r κ u := (Real.exp_pos _).le
    simp_rw [norm_mul,mul_pow,Real.norm_of_nonneg (h₀ _),←mul_assoc,earlier_half_identity]
  simp_rw [he]
  refine earlier_pair_rms hm ?_ p hr (half_pos hk)
  intro u
  have h₀ : 0 ≤ earlierHalfLeg p r κ u := (Real.exp_pos _).le
  have h₁ : earlierHalfLeg p r κ u ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  by_cases h : 1 ≤ m₀ ∧ m₀*r/2 ≤ dist u.1 u.2
  · refine ((hv h.1 u h.2).scale (earlierHalfLeg p r κ u)).mono ?_
    rw [Real.norm_of_nonneg h₀]
    exact mul_le_of_le_one_left (by positivity) h₁
  refine ((hb u).scale (earlierHalfLeg p r κ u)).mono ?_
  rw [Real.norm_of_nonneg h₀]
  apply mul_le_mul_of_nonneg_right _ ha
  by_cases h₂ : 1 ≤ m₀
  · have hh := lt_of_not_ge (fun h₃ => h ⟨h₂,h₃⟩)
    have ht := dist_triangle p.1 u.1 p.2
    rw [dist_comm p.1 u.1] at ht
    have hu : (m₀-1)/2 ≤ (dist u.1 p.1 + dist u.2 p.2)/r :=
      (le_div_iff₀ hr).mpr (by linarith only [ht,hd,hh,dist_triangle u.1 u.2 p.2,hr])
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hu (show 0 ≤ κ/3 by positivity))
  exact h₁.trans (Real.one_le_exp_iff.mpr (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
    (by positivity) (sub_nonpos.mpr (le_of_not_ge h₂)))))

end Gauge.Board
end Critical.Shield.Method.Vary