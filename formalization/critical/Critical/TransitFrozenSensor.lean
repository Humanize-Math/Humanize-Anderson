import Critical.TransitFixedCompression
import Critical.AnnulusBallKinetic
import Critical.AnnulusFrozenGain

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFrozenSensorInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
theorem frozen_slope_bound (hj : j < s.grid.k) (z : ℕ → Ω) (v : Input) (D : Op)
    (S : Set UnitTorus) (p : H) (hp : ‖p‖ ≤ K) :
    |Frozen.Reference.slope h (decisionMatrix) j z v D S p| ≤
      2*(K^2/(δ₀)+1)*formPrice τ (δ₀) (q.setup.potential/s.startTime) v D := by
  have ht := s.grid.pos (j+1)
  have hc : 0 < (δ₀) := mul_pos (by norm_num) q.setup.pos
  have hg : Screen.Lower (decisionMatrix) (Screen.form (h.frozenLayer j z)) τ (δ₀) :=
    h.frozen_sensor hj (restore W z)
  let f := (Local.maximizing S p ht hc hg).choose
  have hf : Local.Maximizing (decisionMatrix) (h.frozenLayer j z) τ S p f :=
    (Local.maximizing S p ht hc hg).choose_spec
  have hm := div_nonneg q.setup.bound s.startTime_pos.le
  let R := formPrice τ (δ₀) (q.setup.potential/s.startTime) v D
  have hR : 0 ≤ R := formPrice_nonneg ht hc hm _ _
  let Q (n : ℕ) := -Screen.form (insertion v D) (f n)
  have hr := (Frozen.Reference.relative h hj z h.frozen_above v D).cauchy ht hc hg hR hf
  have h₁ : Tendsto Q atTop (𝓝 (limUnder atTop Q)) := hr.tendsto_limUnder
  let V := Local.value (decisionMatrix) (h.frozenLayer j z) τ S p
  have h₂ : V ≤ K^2/(δ₀)*τ := by
    refine (div_le_iff₀ ht).mp ((Local.range S p ht hc hg).2.trans ?_)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hp 2) hc.le
  have h₃ : |limUnder atTop Q| ≤ R*(2*(V+τ)) := by
    refine le_of_tendsto h₁.abs ?_
    filter_upwards [hf.2.eventually (lt_mem_nhds (sub_lt_self V ht))] with n hn
    have hu : Local.close (decisionMatrix) (h.frozenLayer j z) τ S p (f n) τ :=
      ⟨hf.1 n,by exact (sub_le_comm.mp (le_of_lt hn))⟩
    have he := Frozen.Reference.relative h hj z h.frozen_above v D (f n)
    unfold Q
    rw [abs_neg]
    exact he.trans (mul_le_mul_of_nonneg_left (hu.bounded ht hc hg) hR)
  rw [Frozen.Reference.slope,Local.derivative,dif_pos (And.intro ht (And.intro hc hg)),abs_div,abs_of_pos ht]
  refine (div_le_iff₀ ht).mpr (h₃.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add h₂ le_rfl) (by norm_num)) hR).trans_eq ?_))
  unfold R
  ring

theorem frozen_slope_add (hj : j < s.grid.k) (z : ℕ → Ω)
    (v : Input) (D U : Op) (S : Set UnitTorus) (p : UnitTorusL2) :
    Frozen.Reference.slope h (decisionMatrix) j z v (D+U) S p = Frozen.Reference.slope h (decisionMatrix) j z v D S p + Frozen.Reference.slope h (decisionMatrix) j z 0 U S p := by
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
  have hh : F v (D+U) = fun n => F v D n + F 0 U n := by
    funext n
    have he (f : UnitTorusDomain) : kineticJet (0:State) f = 0 := by
      have hh := kineticJet_bound (0:State) f
      have hv : Trajectory.Body.kinetic (0:State) = 0 := rfl
      rw [hv,norm_zero,mul_zero,zero_mul] at hh
      exact norm_le_zero_iff.mp hh
    simp only [F,Frozen.Reference.insertion,Screen.form,LinearMap.add_apply,LinearMap.comp_apply,
      Submodule.subtype_apply,ContinuousLinearMap.coe_coe,ContinuousLinearMap.add_apply,
      inner_add_left,Complex.add_re,Prod.fst_zero,Prod.snd_zero,he,inner_zero_left,Complex.zero_re]
    ring
  have he := tendsto_nhds_unique (hs v (D+U))
    (((hs v D).add (hs 0 U)).congr (fun n => (congrFun hh n).symm))
  unfold Frozen.Reference.slope Local.derivative
  simp only [dif_pos (And.intro ht (And.intro hd hg))]
  exact (congrArg (· / τ) he).trans (add_div _ _ _)

theorem frozen_kinetic_sensor (hj : j < s.grid.k) (z : ℕ → Ω) {v : Input} {D : Op} {η : ℝ}
    (hp : RateProbes s K) (hv : ‖kinetic v.2.1‖ * s.reserve ≤ η) (hd : ‖D‖ ≤ η)
    (x : UnitTorus) :
    ‖h.frozenVectorRate j z v D x‖ ≤ Board.sensorCost q K * τ * η := by
  have ht := s.grid.pos (j+1)
  have hc : 0 < (δ₀) := mul_pos (by norm_num) q.setup.pos
  have he := (norm_nonneg _).trans hd
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg
    (Board.sensorCost_nn _ _) ht.le) he)]
  intro i
  rw [Real.norm_eq_abs]
  exact ((h.frozen_slope_bound hj z v D _ _ (hp j hj x i)).trans
    (mul_le_mul_of_nonneg_left (kinetic_velocity hj hv hd) (by positivity))).trans_eq
      (by unfold Board.sensorCost;ring)

theorem frozen_kinetic_update (hj : j < s.grid.k) (z : ℕ → Ω) {v : Input} {D : Op} {η : ℝ}
    (hp : RateProbes s K) (hv : ‖kinetic v.2.1‖ * s.reserve ≤ η) (hd : ‖D‖ ≤ η) :
    ‖s.update j (h.frozenRate j z v D)‖ ≤ allGain m K * η := by
  have ht := s.grid.pos (j+1)
  have hc : 0 < (δ₀) := mul_pos (by norm_num) q.setup.pos
  have he := (norm_nonneg _).trans hd
  have hu := responseGain_nonneg m
  let L := 2*(K^2/(δ₀)+1)*(137*η*(τ/(δ₀)))
  have hl : 0 ≤ L := by unfold L; positivity
  refine (update_norm s j _ (mul_nonneg hu hl) ?_).trans_eq ?_
  · intro x
    apply h.frozen_local_sensor z v D hl
    intro y _
    rw [pi_norm_le_iff_of_nonneg hl]
    intro i
    rw [Real.norm_eq_abs]
    exact (h.frozen_slope_bound hj z v D _ _ (hp j hj y i)).trans
      (mul_le_mul_of_nonneg_left (kinetic_velocity hj hv hd) (by positivity))
  unfold priceAt L allGain
  field_simp
  ring

end Room

end Gauge
end Critical.Shield.Method.Vary
