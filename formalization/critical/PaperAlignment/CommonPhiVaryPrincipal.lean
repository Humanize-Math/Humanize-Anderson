import PaperAlignment.CommonPhiVarySymbols

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiVaryPrincipalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open Method Method.Vary Method.MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open VaryMatrix

variable {t δ : ℝ} {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}
variable {Gₐ : KineticMatrix} {hₐ : matrixCube Gₐ (1/8)}
local notation "decisionMatrix" => matrixHeat Gₐ hₐ


open RealAxis.HeatSymbol Method.Vary.Lens
namespace PhiPlane
variable {H : ℕ → KineticMatrix} {hH : ∀ n, matrixCube (H n) (1/8)} (hm : Approaching H Gₐ)
local notation "αₙ" => fun n => matrixHeat (H n) (hH n)
local notation "α₀" => matrixHeat Gₐ hₐ

open private jet_sub jet_secant from PaperAlignment.CommonPhiLayers
variable (h : PhiPlane s hₐ w) (ha : ∀ n, PhiPlane s (hH n) (a n))
  (hb : ∀ n, PhiPlane s (hH n) (b n))

theorem bare_principal_cont (ht : Tendsto a atTop (𝓝 w)) (j : ℕ) :
    Tendsto (fun n => principal ((ha n).stage j).ref) atTop
      (𝓝 (principal (h.stage j).ref)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hd : Tendsto (fun n => 4*dist (a n) w) atTop (𝓝 0) := by
    simpa using (ht.dist (tendsto_const_nhds (x := w))).const_mul (4:ℝ)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hd
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro f
  obtain ⟨hg,he⟩ := h.allowed.phiSymbol hₐ j
  obtain ⟨hg',he'⟩ := (ha n).allowed.phiSymbol (hH n) j
  rw [ContinuousLinearMap.sub_apply,principal_apply,principal_apply,stage,stage,he',he]
  have hu (i k) : |G (a n).2.1 i k - G w.2.1 i k| ≤ dist (a n) w := by
    rw [G,G,Matrix.of_apply,Matrix.of_apply,add_sub_add_left_eq_sub,← Real.norm_eq_abs]
    exact (norm_le_pi_norm ((a n).2.1.2.2-w.2.1.2.2) (Trajectory.Body.index i k)).trans
      Position.kinetic_dist
  exact (matrixKinetic_change hg' hg dist_nonneg hu (Lens.lift f)).trans_eq (by rw [Lens.lift_repr])

theorem bare_principal_chord (ch : Chord θ a b w v) (j : ℕ) :
    Chord θ (fun n => principal ((ha n).stage j).ref) (fun n => principal ((hb n).stage j).ref)
      (principal (h.stage j).ref) (Lens.jet v.2.1) := by
  refine ⟨ch.ne,h.bare_principal_cont ha ch.fst j,h.bare_principal_cont hb ch.snd j,?_⟩
  have ht := ch.vel.snd_nhds.fst_nhds
  have hc : Tendsto (fun n => 4*‖kinetic (((θ n)⁻¹ • (a n-b n)).2.1 - v.2.1)‖) atTop (𝓝 0) := by
    simpa only [sub_self,map_zero,norm_zero,mul_zero,Function.comp_def] using
      (((kinetic.continuous.tendsto _).comp (ht.sub_const v.2.1)).norm.const_mul (4:ℝ))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => ?_) hc)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro f
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    principal_apply,principal_apply,←jet_secant]
  change ‖kineticJet _ (Lens.lift f)-kineticJet _ (Lens.lift f)‖ ≤ _
  rw [jet_sub]
  exact (kineticJet_bound _ _).trans_eq (by rw [Lens.lift_repr])

end PhiPlane
end Critical.Shield.Prescribed
