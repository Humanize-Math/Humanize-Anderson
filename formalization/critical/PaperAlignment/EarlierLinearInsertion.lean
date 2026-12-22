import PaperAlignment.EarlierFocusedState
import Critical.TransitFrozenCoupling
import Critical.MeterSensorPhysical
import PaperAlignment.EarlierSplitComplex

/-! Joint real-linearity in the forcing and preceding operator at every valid level. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierLinearInsertionUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3500000
set_option Elab.async false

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
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
open RealAxis.HeatSymbol
local notation "H" => UnitTorusL2

open scoped ContinuousMap

theorem earlier_kinetic_pair_add (v w : State) (u : UnitTorusDomain) :
    kineticJet (v+w) u = kineticJet v u + kineticJet w u := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [map_add,lp.coeFn_add,Pi.add_apply,kineticJet_repr,kineticJet_repr,kineticJet_repr,
    ← add_mul,← Complex.ofReal_add]
  congr 2
  simp only [matrixSymbol,add_sub_add_left_eq_sub,matrixForm,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [G,Matrix.of_apply,Prod.snd_add,Pi.add_apply]
  ring

theorem earlier_pair_add (hj : j < s.grid.k) (z : ℕ → Ω)
    (v v' : Input) (D U : Op) (f : H) :
    h.earlierRow hj z (v+v') (D+U) f = h.earlierRow hj z v D f + h.earlierRow hj z v' U f := by
  simp only [earlierRow,Frozen.Reference.insertion,Screen.form,LinearMap.add_apply,
    LinearMap.comp_apply,Submodule.subtype_apply,ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.add_apply,Prod.snd_add,Prod.fst_add,earlier_kinetic_pair_add,
    inner_add_left,Complex.add_re]
  ring

theorem earlier_frozen_pair_add (hj : j < s.grid.k) (z : ℕ → Ω)
    (v v' : Input) (D U : Op) (S : Set UnitTorus) (p : UnitTorusL2) :
    Frozen.Reference.slope h (decisionMatrix) j z (v+v') (D+U) S p =
      Frozen.Reference.slope h (decisionMatrix) j z v D S p +
      Frozen.Reference.slope h (decisionMatrix) j z v' U S p := by
  have ht := s.grid.pos (j+1)
  have hd : 0 < δ₀ := mul_pos (by norm_num) q.setup.pos
  have hg : Screen.Lower (decisionMatrix) (Screen.form (h.frozenLayer j z)) τ (δ₀) :=
    h.frozen_sensor hj (restore W z)
  have hm := div_nonneg q.setup.bound s.startTime_pos.le
  let f := (Local.maximizing S p ht hd hg).choose
  have hf : Local.Maximizing (decisionMatrix) (h.frozenLayer j z) τ S p f :=
    (Local.maximizing S p ht hd hg).choose_spec
  let F (u : Input) (V : Op) (n : ℕ) :=
    -Screen.form (Frozen.Reference.insertion u V) (f n)
  have hs (u : Input) (V : Op) :
      Tendsto (F u V) atTop (𝓝 (limUnder atTop (F u V))) := by
    have hc := (Frozen.Reference.relative h hj z h.frozen_above u V).cauchy ht hd hg (formPrice_nonneg ht hd hm _ _) hf
    exact hc.tendsto_limUnder

  have hh : F (v+v') (D+U) = fun n => F v D n + F v' U n := by
    funext n
    simp only [F,Frozen.Reference.insertion,Screen.form,LinearMap.add_apply,LinearMap.comp_apply,
      Submodule.subtype_apply,ContinuousLinearMap.coe_coe,ContinuousLinearMap.add_apply,
      Prod.snd_add,Prod.fst_add,earlier_kinetic_pair_add,inner_add_left,Complex.add_re]
    ring
  have he := tendsto_nhds_unique (hs (v+v') (D+U))
    (((hs v D).add (hs v' U)).congr (fun n => (congrFun hh n).symm))
  unfold Frozen.Reference.slope Local.derivative
  simp only [dif_pos (And.intro ht (And.intro hd hg))]
  exact (congrArg (· / τ) he).trans (add_div _ _ _)

theorem earlier_response_pair_add (hj : j < s.grid.k) (z : ℕ → Ω) (v v' : Input) (D U : Op)
    (x : UnitTorus) :
    h.frozenOutputRate j z (v+v') (D+U) x =
      h.frozenOutputRate j z v D x + h.frozenOutputRate j z v' U x := by
  have he : h.frozenVectorRate j z (v+v') (D+U) x =
      h.frozenVectorRate j z v D x + h.frozenVectorRate j z v' U x :=
    funext fun _ => h.earlier_frozen_pair_add hj z v v' D U _ _
  rw [frozenOutputRate,frozenOutputRate,frozenOutputRate,he,map_add,map_add]

theorem earlier_rates_pair_add (hj : j < s.grid.k) (z : ℕ → Ω) (v v' : Input) (D U : Op) :
    h.frozenRate j z (v+v') (D+U) = h.frozenRate j z v D + h.frozenRate j z v' U := by
  let r := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  have he : m.d.spread r (h.frozenOutputRate j z (v+v') (D+U)) =
      m.d.spread r (h.frozenOutputRate j z v D) + m.d.spread r (h.frozenOutputRate j z v' U) := by
    unfold Density.spread
    simp only [h.earlier_response_pair_add hj z v v' D U,add_smul]
    exact integral_add (h.frozen_integrable hj z v D) (h.frozen_integrable hj z v' U)
  rw [frozenRate,frozenRate,frozenRate,he]
  ext x
  simp only [activateRate,ContinuousMap.coe_mk,ContinuousMap.add_apply,map_add]

theorem earlier_response_pair_scale (hj : j < s.grid.k) (z : ℕ → Ω)
    (c : ℝ) (v : Input) (D : Op) (x : UnitTorus) :
    h.frozenOutputRate j z (c • v) (c • D) x = c • h.frozenOutputRate j z v D x := by
  rw [frozenOutputRate,frozenOutputRate,h.frozen_vector_scale hj,map_smul,map_smul]

theorem earlier_rates_pair_scale (hj : j < s.grid.k) (z : ℕ → Ω)
    (c : ℝ) (v : Input) (D : Op) :
    h.frozenRate j z (c • v) (c • D) = c • h.frozenRate j z v D := by
  let r := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  have he : m.d.spread r (h.frozenOutputRate j z (c • v) (c • D)) =
      c • m.d.spread r (h.frozenOutputRate j z v D) := by
    unfold Density.spread
    simp only [h.earlier_response_pair_scale hj z c v D,smul_assoc]
    exact integral_smul _ _
  rw [frozenRate,frozenRate,he]
  ext x
  simp only [activateRate,ContinuousMap.coe_mk,ContinuousMap.smul_apply,map_smul]

theorem earlier_mask_pair_add (hj : j < s.grid.k) (z : ℕ → Ω) (v v' : Input) (D U : Op) :
    h.maskRate j z (v+v') (D+U) = h.maskRate j z v D + h.maskRate j z v' U := by
  simp only [h.rate_sensor hj,h.earlier_rates_pair_add hj]

theorem earlier_mask_pair_scale (hj : j < s.grid.k) (z : ℕ → Ω) (c : ℝ) (v : Input) (D : Op) :
    h.maskRate j z (c • v) (c • D) = c • h.maskRate j z v D := by
  simp only [h.rate_sensor hj,h.earlier_rates_pair_scale hj]

end Room
end Gauge
end Critical.Shield.Method.Vary
end
