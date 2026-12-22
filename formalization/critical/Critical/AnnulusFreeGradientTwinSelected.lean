import Critical.AnnulusFreeGradientTwinGain
import Critical.AnnulusFreeGradientTwinTape
import Critical.MeterSensorJets
import Critical.SpatialFourthColumn
import Critical.TransitFixedRitz
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusTwinSelectedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R M γ : ℝ} {f : UnitTorusDomain}

open Alarm.OffBall.Collar

local notation "r₁" => Real.sqrt (τ)

def chosenStage (hj : j < s.grid.k) (z : ℕ → Ω) :
    Stage (decisionMatrix) (h.frozenLayer j z) τ (δ₀) where
  pos := s.grid.pos _
  lower := Frozen.Reference.lower h hj z h.frozen_above
  symm := (h.frozenStage j).symmetric (restore W z)
  R := h.selected hj z
  eqn := Frozen.Reference.inverse h hj z h.frozen_above

theorem frozen_change (hj : j < s.grid.k) (z z' : ℕ → Ω) (u : UnitTorusDomain) :
    h.frozenLayer j z u - h.frozenLayer j z' u =
      s.potentialAt j w z (u:H) - s.potentialAt j w z' (u:H) := by
  change ((h.frozenStage j).ref.D u + h.frozenV j z (u:H)) -
    ((h.frozenStage j).ref.D u + h.frozenV j z' (u:H)) = _
  rw [add_sub_add_left_eq_sub,h.frozenV_eq hj.le]

private theorem selected_decay {C d r δ g : ℝ} (hd : 0 < δ) (hC : 0 < C)
    (hg : g ≤ d/8) (hr : 0 ≤ R/r) :
    C*Real.exp (-d*(R/4/r)) ≤ δ*(Real.sqrt (C/δ)*Real.exp (-(g*(R/r))))^2 := by
  rw [mul_pow,Real.sq_sqrt (by positivity),← mul_assoc,mul_div_cancel₀ _ hd.ne',sq,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
  have he := mul_le_mul_of_nonneg_right hg hr
  rw [show -d*(R/4/r) = -(d/4)*(R/r) by ring]
  linarith only [he]

/-- Exponential control for the columns defining the decision probes.
The radius of agreement is independent of the compression radius. -/
theorem matched_selected (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles) :
    ∃ D C γ : ℝ, 1 ≤ D ∧ 0 < C ∧ 0 < γ ∧ ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k), let r := Real.sqrt (s.grid.t (j+1))
      ∀ {x : UnitTorus} {R : ℝ}, D*r ≤ R →
      ∀ {z z' : ℕ → Ω}, matchOn j (m.restoredTape W φ h.data.i s.grid j z)
        (m.restoredTape W φ h.data.i s.grid j z') x R →
      ∀ l : Fin (m.probes r).m, let f := (m.probes r).p l x
        ‖h.selected hj z f - h.selected hj z' f‖ ≤
          s.grid.t (j+1)*(C*Real.exp (-(γ*(R/r)))) := by
  obtain ⟨M,θ,hM,hθ,hm⟩ := paired_amounts W φ m B hp
  obtain ⟨D,hD,hh⟩ := form_budget q.setup hM hθ
  obtain ⟨b,K,hb,hp⟩ := hp
  obtain ⟨C,d,hC,hd,hf⟩ := frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos hb K
  let L := Cascade.cost q.setup M 1
  have hL : 0 < L := Cascade.cost_pos q.setup hM zero_lt_one
  let δ := 10*q.setup.δ
  have hδ : 0 < δ := mul_pos (by norm_num) q.setup.pos
  let ε := Real.sqrt (C/δ)
  have he : 0 < ε := Real.sqrt_pos.mpr (div_pos hC hδ)
  let γ := min (θ/4) (d/8)
  have hg : 0 < γ := by unfold γ;positivity
  refine ⟨D,5*(ε+L*(ε+|K|/δ)/δ),γ,hD,by positivity,hg,?_⟩
  have hπ : ∀ᶠ r : ℝ in 𝓝[>] 0, 2*Real.pi*r ≤ 1 := by
    have hh : Tendsto (fun r : ℝ => 2*Real.pi*r) (𝓝[>] 0) (𝓝 (2*Real.pi*0)) :=
      (continuous_const.mul continuous_id').continuousWithinAt
    exact (hh.eventually (gt_mem_nhds (by simp : 2*Real.pi*(0:ℝ) < 1))).mono
      fun _ hx => le_of_lt hx
  filter_upwards [hm,Method.meshes (hπ.and hp) q.setup] with A ha hu s w h j hj r x R hR z z' hx l f
  have hr : 0 < r := Real.sqrt_pos.mpr (s.grid.pos _)
  have hR' : 0 < R := (mul_pos (zero_lt_one.trans_le hD) hr).trans_le hR
  have ht : s.grid.t j ≤ r^2 :=
    (s.grid.step j hj).1.trans_eq (Real.sq_sqrt (s.grid.pos _).le).symm
  obtain ⟨h₁,h₂⟩ := hh s.grid hj hr ht hR
  obtain ⟨hπ',hl⟩ := hu s.grid j hj
  have hz := hf rfl h hj (Frozen.cube hδ q.setup.small) h.frozen_above hπ' hl
  obtain ⟨hk,ht₁⟩ := hz z x l
  have ht₂ := (hz z' x l).2
  have ht₃ := selected_decay hδ hC (min_le_right (θ/4) (d/8))
    (div_nonneg hR'.le hr.le)
  refine (h.chosenStage hj z).twin_gain (h.chosenStage hj z') hδ he.le hL.le
    (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    (hk.trans (le_abs_self K)) ht₃ (ht₁ (R/4)) (ht₂ (R/4)) ?_
  intro u hsu
  rw [h.frozen_change hj]
  refine ((ha h hj).potential hj hM hx h₁ hsu).trans (mul_le_mul_of_nonneg_right
    (h₂.trans ?_) (norm_nonneg _))
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)))) hL.le

end Room
end Gauge
end Critical.Shield.Method.Vary
