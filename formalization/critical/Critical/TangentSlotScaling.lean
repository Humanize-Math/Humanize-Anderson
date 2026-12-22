import Critical.TransitFrozenSensor

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotScalingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

theorem kinetic_scale (c : ℝ) (v : State) (u : UnitTorusDomain) :
    kineticJet (c • v) u = c • kineticJet v u := by
  rw [← Complex.coe_smul]
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [map_smul,lp.coeFn_smul,Pi.smul_apply,kineticJet_repr,kineticJet_repr,
    smul_eq_mul,← mul_assoc,← Complex.ofReal_mul]
  congr 2
  simp only [matrixSymbol,add_sub_add_left_eq_sub,matrixForm,← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [G,Matrix.of_apply,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
  ring

theorem frozen_slope_scale (hj : j < s.grid.k) (z : ℕ → Ω)
    (c : ℝ) (v : Input) (D : Op) (S : Set UnitTorus) (p : UnitTorusL2) :
    Frozen.Reference.slope h (decisionMatrix) j z (c • v) (c • D) S p =
      c * Frozen.Reference.slope h (decisionMatrix) j z v D S p := by
  have ht := s.grid.pos (j+1)
  have hd : 0 < δ₀ := mul_pos (by norm_num) q.setup.pos
  have hg : Screen.Lower (decisionMatrix) (Screen.form (h.frozenLayer j z)) τ (δ₀) :=
    h.frozen_sensor hj (restore W z)
  have hm := div_nonneg q.setup.bound s.startTime_pos.le
  let f := (Local.maximizing S p ht hd hg).choose
  have hf : Local.Maximizing (decisionMatrix) (h.frozenLayer j z) τ S p f :=
    (Local.maximizing S p ht hd hg).choose_spec
  let F (u : Input) (V : Op) (n : ℕ) :=
    -Screen.form (insertion u V) (f n)
  have hs (u : Input) (V : Op) :
      Tendsto (F u V) atTop (𝓝 (limUnder atTop (F u V))) := by
    have hc := (Frozen.Reference.relative h hj z h.frozen_above u V).cauchy ht hd hg (formPrice_nonneg ht hd hm _ _) hf
    exact hc.tendsto_limUnder

  have hh : F (c • v) (c • D) = fun n => c * F v D n := by
    funext n
    simp only [F,Frozen.Reference.insertion,Screen.form,LinearMap.add_apply,LinearMap.comp_apply,
      Submodule.subtype_apply,ContinuousLinearMap.coe_coe,ContinuousLinearMap.smul_apply,
      Prod.smul_snd,Prod.smul_fst,kinetic_scale,← smul_add,← Complex.coe_smul,
      inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,mul_neg]
  have he := tendsto_nhds_unique (hs (c • v) (c • D))
    (((hs v D).const_mul c).congr (fun n => (congrFun hh n).symm))
  unfold Frozen.Reference.slope Local.derivative
  simp only [dif_pos (And.intro ht (And.intro hd hg))]
  exact (congrArg (· / τ) he).trans (mul_div_assoc _ _ _)

theorem frozen_vector_scale (hj : j < s.grid.k) (z : ℕ → Ω) (c : ℝ)
    (v : Input) (D : Op) (x : UnitTorus) :
    h.frozenVectorRate j z (c • v) (c • D) x = c • h.frozenVectorRate j z v D x :=
  funext fun _ => h.frozen_slope_scale hj z c v D _ _

end Room
end Gauge
end Critical.Shield.Method.Vary

