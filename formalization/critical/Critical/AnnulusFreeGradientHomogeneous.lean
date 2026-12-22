import Critical.TransitFrozenSensor
import Critical.SpatialFourthNoisePath
import Critical.AnnulusFreeGradientInsertion

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance gradientHomogenizeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem slope_scale (hj : j < s.grid.k) (z : ℕ → Ω)
    (c : ℝ) (D : Op) (S : Set UnitTorus) (p : UnitTorusL2) :
    Frozen.Reference.slope h (decisionMatrix) j z 0 (c • D) S p =
      c * Frozen.Reference.slope h (decisionMatrix) j z 0 D S p := by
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
  have hh : F 0 (c • D) = fun n => c * F 0 D n := by
    funext n
    have he (f : UnitTorusDomain) : kineticJet (0:State) f = 0 := by
      have hh := kineticJet_bound (0:State) f
      have hv : Trajectory.Body.kinetic (0:State) = 0 := rfl
      rw [hv,norm_zero,mul_zero,zero_mul] at hh
      exact norm_le_zero_iff.mp hh
    simp only [F,Frozen.Reference.insertion,Screen.form,LinearMap.add_apply,LinearMap.comp_apply,
      Submodule.subtype_apply,ContinuousLinearMap.coe_coe,ContinuousLinearMap.smul_apply,
      Prod.fst_zero,Prod.snd_zero,he,zero_add]
    rw [← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul]
    ring
  have he := tendsto_nhds_unique (hs 0 (c • D))
    (((hs 0 D).const_mul c).congr (fun n => (congrFun hh n).symm))
  unfold Frozen.Reference.slope Local.derivative
  simp only [dif_pos (And.intro ht (And.intro hd hg))]
  exact (congrArg (· / τ) he).trans (mul_div_assoc _ _ _)

theorem output_scale (hj : j < s.grid.k) (z : ℕ → Ω)
    (c : ℝ) (D : Op) (x : UnitTorus) :
    h.frozenOutputRate j z 0 (c • D) x = c • h.frozenOutputRate j z 0 D x := by
  have he : h.frozenVectorRate j z 0 (c • D) x = c • h.frozenVectorRate j z 0 D x :=
    funext fun _ => h.slope_scale hj z c D _ _
  rw [frozenOutputRate,frozenOutputRate,he,map_smul,map_smul]

theorem mask_scale (hj : j < s.grid.k) (z : ℕ → Ω)
    (c : ℝ) (D : Op) :
    h.frozenRate j z 0 (c • D) = c • h.frozenRate j z 0 D := by
  let r := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  have he : m.d.spread r (h.frozenOutputRate j z 0 (c • D)) =
      c • m.d.spread r (h.frozenOutputRate j z 0 D) := by
    unfold Density.spread
    simp only [h.output_scale hj z c D,smul_assoc]
    exact integral_smul _ _
  rw [frozenRate,frozenRate,he]
  ext x
  simp only [activateRate,ContinuousMap.coe_mk,ContinuousMap.smul_apply,map_smul]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (π : ℕ → E →L[ℝ] RealTorusL2)

theorem jitter_scale (j : ℕ) (z : ℕ → Ω) (c : ℝ) (d : E) :
    h.jitterSheet π j z (c • d) = c • h.jitterSheet π j z d := by
  have he : FrozenLeg.fresh h π j (c • d) = c • FrozenLeg.fresh h π j d := by
    unfold FrozenLeg.fresh
    rw [map_smul]
    simp only [Pi.smul_apply,Submodule.coe_smul_of_tower,Submodule.coe_smul]
    rw [smul_comm]
  unfold jitterSheet
  rw [he]
  ext x
  simp only [jitterImpulse,Chord.jitterSlope,Chord.vary,activateRate,ContinuousMap.coe_mk,
    ContinuousMap.smul_apply,map_smul]

theorem incidence_scale (hj : j < s.grid.k) (z : ℕ → Ω) (c : ℝ) (d : E) :
    h.incidence π j z (c • d) = c • h.incidence π j z d := by
  rw [incidence,incidence,map_smul,h.mask_scale hj,h.jitter_scale,smul_add]

end Room
end Gauge
end Critical.Shield.Method.Vary
