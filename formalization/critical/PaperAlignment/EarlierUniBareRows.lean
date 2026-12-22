import PaperAlignment.EarlierUniInitialPrice
import PaperAlignment.EarlierUniStartFar
import PaperAlignment.EarlierBriefJoin

/-! Both the near comparison and the separated entries act on the original initial row at the chosen heat width. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniBareRowsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

open Alarm.OffBall Alarm.Selection
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y
local notation "pairs" => ((ℕ → Ω) × (ℕ → Ω))
variable {σ U γ η δ ξ K₂ D F S H : ℝ} {hσ : 0 < σ}
variable {Λ Λ' : Set (ℕ → Ω)} {Y₀ : (ℕ → Ω) → ℝ}
variable {d} {e} {X : TangentV} {ρ c : ℕ}

def UniStartRows (d : Board s w N θ M) (e : s.Shot y) {σ : ℝ} (hσ : 0 < σ) (ρ c : ℕ)
    (X : TangentV) (H γ : ℝ) :=
  ∀ (p : PT) {u : ℝ}, 0 ≤ u → u*Real.exp y ≤ dist p.1 p.2 →
    Bound ((ν₀).restrict (d.room.self_of_nhds.safe (s.grid.firstFace y))) ρ
      (d.shortRowEntry hσ (Nat.zero_le (endIndex)) X e.bound e.arc p)
      (A^c*Real.exp (-(γ*u))*H/2)

def UniStartDifference (d : Board s w N θ M) (e : s.Shot y) {σ : ℝ} (hσ : 0 < σ)
    (ρ : ℕ) (X : TangentV) (Λ Λ' : Set (ℕ → Ω)) (p : PT) (U H : ℝ) :=
  ∃ Y : pairs → ℝ, Bound (twins W (testing U p.1)) ρ Y H ∧
    ∀ᵐ b ∂twins W (testing U p.1), b.1 ∉ Λ → b.2 ∉ Λ → b.1 ∉ Λ' → b.2 ∉ Λ' →
      b.1 ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
      b.2 ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
      let T := d.shortRowEntry hσ (Nat.zero_le (endIndex)) X e.bound e.arc p
      ‖T b.1 - T b.2‖ ≤ Y b

theorem uni_start_far_comparison (hρ : ρ ≠ 0) (p : PT)
    (h : d.UniStartRows e hσ ρ c X H γ) (hR : 0 ≤ R) (hd : R/240 ≤ dist p.1 p.2)
    (hm : A^c*Real.exp (-(γ*(R/240/obsR)))*H ≤ S) :
    d.UniStartDifference e hσ ρ X Λ Λ' p U S := by
  let V := d.shortRowEntry hσ (Nat.zero_le (endIndex)) X e.bound e.arc p
  let T := (h₀).safe (obs)
  have hc := (rawInfo W (testing U p.1)).le
  have ht := (h₀).safe_meas e.bound
  have hh := (h p (by positivity : 0 ≤ R/240/obsR)
    ((div_mul_cancel₀ _ (Real.exp_pos _).ne').le.trans hd)).indicator ht
  have hv := (hh.norm.lift _ (Twin.first ν₀ hc)).add (hh.norm.lift _ (Twin.second ν₀ hc)) hρ
  refine ⟨_,hv.mono (by linarith only [hm]),?_⟩
  apply Eventually.of_forall
  intro b _ _ _ _ h₁ h₂ T'
  change ‖V b.1 - V b.2‖ ≤ ‖T.indicator V b.1‖ + ‖T.indicator V b.2‖
  rw [Set.indicator_of_mem h₁,Set.indicator_of_mem h₂]
  exact norm_sub_le _ _

theorem uni_start_close_comparison (p : PT)
    (h : d.UniFirstTwins hσ e Λ Λ' p.1 ρ U R δ S)
    (hb : d.BriefBare e hσ Λ n Y₀)
    (hR : 0 ≤ R) (hd : dist p.1 p.2 ≤ R/240)
    (hX : TrialBudget s w (r₀) X (A^6*H))
    (hm : 4*A^6*S*earlierDecayFloor δ ((Room.focusedExponent m-21)*A) (R/obsR)*H ≤ F) :
    d.UniStartDifference e hσ ρ X Λ Λ' p U F := by
  let V := forward (r₀) w.2.1.2.1 X
  let T := d.shortRowEntry hσ (Nat.zero_le (endIndex)) X e.bound e.arc p
  let Z := earlierDecayFloor δ ((Room.focusedExponent m-21)*A) (R/obsR)
  have hZ : 0 ≤ Z := (Real.exp_pos _).le
  have hc := (rawInfo W (testing U p.1)).le
  obtain ⟨Y,hY,hy⟩ := h
  have hh := (hY.scale (shortSize s V)).scale Z
  rw [Real.norm_of_nonneg (shortSize_nn s V),Real.norm_of_nonneg hZ] at hh
  refine ⟨_,hh.mono ?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hX.short hY.pos) hZ).trans
      ((le_of_eq (by unfold Z; ring)).trans hm)
  have ht : ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (obs) → T z = d.lensFirstEntry e hσ V p z := by
    filter_upwards [hb.2 X] with z hz h₁
    unfold T shortRowEntry
    rw [d.runningRow_block]
    change Reading.shortReport (obsA).positive hσ (d.pointRow e (Nat.zero_le _) X z) p = _
    rw [((hz h₁).2 p).2 0 (Nat.zero_le _),Finset.Ico_self,Finset.sum_empty,add_zero]
    rfl
  filter_upwards [hy V,(Twin.first ν₀ hc).quasiMeasurePreserving.ae ht,
    (Twin.second ν₀ hc).quasiMeasurePreserving.ae ht] with b hf h₁ h₂ h₃ h₄ h₅ h₆ hz hz' T'
  change ‖T b.1 - T b.2‖ ≤ _
  rw [h₁ hz,h₂ hz',norm_sub_rev]
  exact (hf h₃ h₄ h₅ h₆ hz hz' p (by rw [dist_self];positivity) hd).trans_eq
    (by simp only [smul_eq_mul];unfold Z;ring)


end Board
end Gauge
end Critical.Shield.Method.Vary
end