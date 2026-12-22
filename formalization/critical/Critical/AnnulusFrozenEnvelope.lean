import Critical.AnnulusFrozenSensor

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenEnvelopeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot
open scoped ContinuousMap


namespace Room
open Metric Function
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (volume : Measure UnitTorus)
local notation "Op" => UnitTorusOperator
local notation "r" => Real.sqrt (s.grid.t (j+1))

open Tangent Even

theorem frozen_mask_envelope (h : s.Room w) (hj : j < s.grid.k)
    (v : Input) (V : (ℕ → Ω) → Op)
    {E S₀ : Set (ℕ → Ω)} {σ L R : ℝ} (hs : 0 < σ) (hR : 0 ≤ R)
    (hg : Guard ((ν₀).restrict E) (fun y => h.frozen_touch j y \ S₀)
      (fun z y => σ*‖h.frozenVectorRate j z v (V z) y‖) L) (x : UnitTorus) :
    ∃ d : (ℕ → Ω) → ℝ, (∀ z,0 ≤ d z) ∧
      Bound ((ν₀).restrict E) 128 d
        (responseGain m * m.d.squareConstant * (2*(R+2))^4 * L) ∧
      ∀ᵐ z ∂(ν₀).restrict E, z ∉ S₀ → ∀ a, dist a x ≤ R*(r) →
        σ*|h.frozenRate j z v (V z) a| ≤ d z := by
  obtain ⟨F,hm,hf,hb,he,hu⟩ := hg
  have hL : 0 ≤ L := (he x).pos
  let C := responseGain m * (m.d.squareConstant/(r)^4)
  have hr := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  have hc : 0 ≤ C :=
    mul_nonneg (responseGain_nonneg _) (div_nonneg m.d.squareConstant_nonneg (by positivity))
  let S := ball x ((R+2)*(r))
  let Y := C • (fun z => ∫ y in S, F z y ∂ν)
  have hn : ∀ z, 0 ≤ Y z := fun z => mul_nonneg hc (integral_nonneg (hf z))
  have hy₀ : StronglyMeasurable (fun z => ∫ y in S, F z y ∂ν) :=
    hm.stronglyMeasurable.integral_prod_right'
  have hy : AEStronglyMeasurable Y ((ν₀).restrict E) :=
    hy₀.aestronglyMeasurable.const_smul C
  have hh : eLpNorm Y (↑(128 : ℕ)) ((ν₀).restrict E) ≤ ENNReal.ofReal
      (responseGain m * m.d.squareConstant * (2*(R+2))^4 * L) := by
    have hh := Shield.Density.integrate_restricted (P:=Seed.product P)
      ((ν).restrict S) F hm hf hL hb (by decide : (0:ℕ) < 128) (fun y => (he y).upper)
    unfold Y
    rw [eLpNorm_const_smul,← ofReal_norm_eq_enorm,Real.norm_of_nonneg hc]
    refine (mul_le_mul_of_nonneg_left hh (zero_le _)).trans ?_
    rw [← ENNReal.ofReal_mul hc,Measure.real,Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter]
    refine ENNReal.ofReal_le_ofReal (le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Seed.ball_upper x (by positivity : 0 < (R+2)*(r))) hL)
      hc) (le_of_eq ?_))
    unfold C
    field_simp
    ring
  refine ⟨Y,hn,⟨?_,hy,hh⟩,?_⟩
  · have h₁ := responseGain_nonneg m
    have h₂ := m.d.squareConstant_nonneg
    positivity
  filter_upwards [hu] with z hz
  intro hz' a ha
  obtain ⟨b,hb'⟩ := hb z
  have hi : Integrable (F z) ν := by
    have hm' : Measurable (F z) := hm.comp (measurable_const.prodMk measurable_id)
    exact (integrable_const b).mono' hm'.aestronglyMeasurable
      (.of_forall fun y => (Real.norm_of_nonneg (hf z y)).trans_le (hb' y))
  exact h.frozen_weighted_sensor hj z v (V z) hs ha (hf z) hi fun ha' y hy =>
    hz y ⟨h.frozen_touched j z a y ha' hy,hz'⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
