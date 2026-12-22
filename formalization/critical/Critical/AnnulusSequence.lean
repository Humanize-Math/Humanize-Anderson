import Critical.AnnulusWindow

/-! A scale-free factor for the mask variation after one insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularSeqFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : ℕ → ℝ} {a : ℕ → E} {ξ u₀ : E}

private theorem approach_chord {d : E} (ht : Tendsto θ atTop (𝓝 0)) (hn : ∀ n, 0 < θ n)
    (he : ∀ n, dist (a n) (ξ + θ n • d) ≤ θ n ^ 2) :
    Chord θ a (fun _ => ξ) ξ d := by
  have hh : Tendsto (fun n => (θ n)⁻¹ • (a n-ξ)) atTop (𝓝 d) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hh
    refine lt_of_le_of_lt ?_ hh
    rw [dist_eq_norm,← inv_smul_smul₀ (hn n).ne' d,← smul_sub,norm_smul,
      Real.norm_eq_abs,abs_inv,abs_of_pos (hn n),inv_mul_le_iff₀ (hn n),
      sub_sub,← dist_eq_norm,← sq]
    exact he n
  refine ⟨.of_forall fun n => (hn n).ne',?_,tendsto_const_nhds,hh⟩
  have ha := (ht.smul hh).add (tendsto_const_nhds (x:=ξ))
  rw [zero_smul,zero_add] at ha
  exact ha.congr fun n => by rw [smul_inv_smul₀ (hn n).ne',sub_add_cancel]

theorem restricted_path {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    [MeasurableSpace E] [BorelSpace E] {f : Z → E}
    (hr : Rich (μ.map f)) (hf : Measurable f) {P : Z → Prop} (hp : ∀ᵐ z ∂μ, P z)
    (x d : E) :
    ∃ (θ : ℕ → ℝ) (u : ℕ → Z), Tendsto θ atTop (𝓝 0) ∧ (∀ n, P (u n)) ∧
      Chord θ (fun n => f (u n)) (fun _ => x) x d := by
  let t (n : ℕ) := 1/((n:ℝ)+1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hn : ∀ n, 0 < t n := fun n => by unfold t; positivity
  have ha := hr.dense hf (S:={z | P z}) hp
  have hh : ∀ n, ∃ z, P z ∧ dist (f z) (x + t n • d) ≤ t n ^ 2 := by
    intro n
    obtain ⟨_,⟨z,hz,rfl⟩,hm⟩ := Metric.mem_closure_iff.mp
      (ha (x + t n • d)) _ (sq_pos_of_pos (hn n))
    exact ⟨z,hz,by rw [dist_comm];exact hm.le⟩
  choose u hu he using hh
  exact ⟨t,u,ht,hu,approach_chord ht hn he⟩

theorem weak_chord {C : ℝ≥0} {V : E → Operator} {D : E →L[ℝ] Operator}
    (hv : LipschitzWith C V) (hd : Derivative V ξ D)
    (ht : Tendsto θ atTop (𝓝 0)) (h : Chord θ a (fun _ => ξ) ξ u₀) :
    weak (fun n => (θ n)⁻¹ • (V (a n)-V ξ)) atTop (D u₀) := by
  have hn : Tendsto θ atTop (𝓝[≠] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨ht,h.ne⟩
  have he : Tendsto (fun n => (θ n)⁻¹ • (V (a n)-V ξ) - Tangent.Cylindrical.trial V ξ (θ n) u₀) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hh := (h.vel.dist (tendsto_const_nhds (x:=u₀))).const_mul (C:ℝ)
    rw [dist_self,mul_zero] at hh
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hh
    filter_upwards [h.ne] with n hh'
    have hx := trial_lip hv ξ hh' ((θ n)⁻¹ • (a n-ξ)) u₀
    rw [dist_eq_norm,Tangent.Cylindrical.trial,smul_inv_smul₀ hh',add_sub_cancel] at hx
    exact hx
  intro x y
  have hc : Continuous (fun A : Operator => ⟪A x,y⟫_ℂ) :=
    (continuous_id.clm_apply continuous_const).inner continuous_const
  have hm := (((hc.tendsto 0).comp he).add ((hd u₀ x y).comp hn))
  simpa only [Function.comp_def,ContinuousLinearMap.sub_apply,inner_sub_left,sub_add_cancel,
    ContinuousLinearMap.zero_apply,inner_zero_left,zero_add] using hm

end Gauge
end Critical.Shield.Method.Vary
