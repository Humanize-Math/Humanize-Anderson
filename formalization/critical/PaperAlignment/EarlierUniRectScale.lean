import PaperAlignment.EarlierUniRectNear
import PaperAlignment.EarlierUniScalarEvent
import PaperAlignment.EarlierUniScalarBudget

/-! Uniform initial response outside one common null set and prices valid for all couplings. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniRectScaleUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
def RectStartDifference (d : Board s w N θ M) (e : s.Shot y) {σ : ℝ} (hσ : 0 < σ)
    (ρ : ℕ) (X : TangentV) (Λ Λ' : Set (ℕ → Ω)) (E : Set (ℕ → Ω)) (p : PT) (U H : ℝ) :=
  ∃ Y : pairs → ℝ, RectCost P ρ Y H ∧
    ∀ b : pairs, b.1 ∈ E → b.2 ∈ E →
      rawRead W (testing (2*U) p.1) b.1 = rawRead W (testing (2*U) p.1) b.2 → b.1 ∉ Λ → b.2 ∉ Λ → b.1 ∉ Λ' → b.2 ∉ Λ' →
      b.1 ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
      b.2 ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
      let T := d.shortRowEntry hσ (Nat.zero_le (endIndex)) X e.bound e.arc p
      ‖T b.1 - T b.2‖ ≤ Y b

variable {E : Set (ℕ → Ω)}
theorem rect_start_far_comparison (hρ : ρ ≠ 0) (p : PT)
    (h : d.UniStartRows e hσ ρ c X H γ) (hR : 0 ≤ R) (hd : R/240 ≤ dist p.1 p.2)
    (hm : A^c*Real.exp (-(γ*(R/240/obsR)))*H ≤ S) :
    d.RectStartDifference e hσ ρ X Λ Λ' E p U S := by
  let V := d.shortRowEntry hσ (Nat.zero_le (endIndex)) X e.bound e.arc p
  let T := (h₀).safe (obs)
  have ht := (h₀).safe_meas e.bound
  have hh := (h p (by positivity : 0 ≤ R/240/obsR)
    ((div_mul_cancel₀ _ (Real.exp_pos _).ne').le.trans hd)).indicator ht
  refine ⟨fun z => ‖T.indicator V z.1‖ + ‖T.indicator V z.2‖,?_,?_⟩
  · intro μ _ hp hq
    have hv := (hh.norm.lift _ hp).add (hh.norm.lift _ hq) hρ
    exact hv.mono (by linarith only [hm])
  intro b _ _ _ _ _ _ _ h₁ h₂ T'
  change ‖V b.1 - V b.2‖ ≤ ‖T.indicator V b.1‖ + ‖T.indicator V b.2‖
  rw [Set.indicator_of_mem h₁,Set.indicator_of_mem h₂]
  exact norm_sub_le _ _


local notation "samples" => (SProd.sprod (ae ν₀) (ae ν₀))

theorem rect_full_sample {Q : pairs → Prop}
    (h : ∀ᶠ z in samples, Q z) :
    ∃ T : Set (ℕ → Ω), MeasurableSet T ∧ (ν₀).real Tᶜ ≤ 0 ∧
      ∀ z ∈ T, ∀ z' ∈ T, Q (z,z') := by
  obtain ⟨E,hE,_,hc,hf⟩ := rect_event (P:=P) (Q:=Q) MeasurableSet.univ
    (h.mono (fun _ hz _ _ => hz))
  rw [Set.compl_univ,measureReal_empty] at hc
  exact ⟨E,hE,hc,hf⟩

def RectStartAt (d : Board s w N θ M) (e : s.Shot y) {σ : ℝ} (hσ : 0 < σ)
    (ρ c : ℕ) (X : TangentV) (Λ Λ' : Set (ℕ → Ω)) (H γ η D K₂ : ℝ) :=
  d.PinnedStartAt e hσ ρ c X Λ Λ' H γ η D K₂ ∧
  ∃ E : Set (ℕ → Ω), MeasurableSet E ∧ (ν₀).real Eᶜ ≤ 0 ∧
  ∀ (p : PT) {U : ℝ}, D*Real.exp y ≤ U →
    d.RectStartDifference e hσ ρ X Λ Λ' E p U
      ((A^c*Real.exp (-(η*(U/Real.exp y)))+Real.exp (-K₂*A))*H)

theorem rect_start_scaled (hρ : ρ ≠ 0)
    (hX : TrialBudget s w (r₀) X (A^6*H))
    (hb : d.BriefBare e hσ Λ n Y₀)
    (hD : 1 ≤ D) (hδ : 0 < δ) (hg : 0 < γ)
    (hS : 4*A^6*S ≤ A^c)
    (hn : (Room.focusedExponent m - 21)/uniFirstExponent n δ γ ≤ A)
    (hrem : ∀ ξ v : ℝ, A^c*earlierDecayFloor ξ ((Room.focusedExponent m-21)*A) v ≤
        A^c*Real.exp (-(ξ*v))+Real.exp (-K₂*A))
    (h₁ : ∃ Y : pairs → ℝ, RectCost P ρ Y S ∧ ∀ (x : UnitTorus) {U : ℝ}, D*Real.exp y ≤ U →
      d.RectFirstWith hσ e Λ Λ' x U (uniFirstRadius A y U n) δ Y)
    (h₂ : d.UniStartRows e hσ ρ c X H γ) :
    d.RectStartAt e hσ ρ c X Λ Λ' H γ (uniFirstExponent n δ γ) D K₂ := by
  obtain ⟨Y,hY,hy⟩ := h₁
  refine ⟨pinned_start_scaled hρ hX hb hD hδ hg hS hn hrem
    (fun x {U} hu => ⟨Y,hY.law W x U,hy x hu⟩) h₂,?_⟩
  let V := forward (r₀) w.2.1.2.1 X
  have hh := rect_first_precise V hD hδ hy
  have hsingle := hb.2 X
  have hj := hh.and ((tendsto_fst.eventually hsingle).and (tendsto_snd.eventually hsingle))
  obtain ⟨E,hE,hc,hf⟩ := rect_full_sample hj
  refine ⟨E,hE,hc,?_⟩
  intro p U hU
  have ha := s.pos
  have hH := nonneg_of_mul_nonneg_right hX.nn (pow_pos ha _)
  let κ := uniFirstExponent n δ γ
  let R := uniFirstRadius A y U n
  have hU₀ := (mul_nonneg (zero_le_one.trans hD) (Real.exp_pos _).le).trans hU
  obtain ⟨hR,hnear,hfar⟩ := uni_first_radius (n:=n) (y:=y) hU₀
    (by linarith only [s.large] : 1 ≤ A) hδ hg hn
  by_cases hd : R/240 ≤ dist p.1 p.2
  · exact rect_start_far_comparison hρ p h₂ hR hd (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hfar (by positivity : 0 ≤ A^c)).trans (hrem κ _)) hH)
  let Z := earlierDecayFloor δ ((Room.focusedExponent m-21)*A) (R/obsR)
  have hZ : 0 ≤ Z := (Real.exp_pos _).le
  refine ⟨fun z => Z • (shortSize s V • ‖Y z‖),?_,?_⟩
  · intro μ _ hp hq
    have h₁' := hY μ hp hq
    have hh := (h₁'.norm.scale (shortSize s V)).scale Z
    rw [Real.norm_of_nonneg (shortSize_nn s V),Real.norm_of_nonneg hZ] at hh
    refine hh.mono ?_
    have hm := mul_le_mul_of_nonneg_right
       ((mul_le_mul hS hnear (Real.exp_pos _).le (by positivity)).trans (hrem κ _)) hH
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hX.short h₁'.pos) hZ).trans
      ((le_of_eq (by unfold Z; ring)).trans hm)
  intro z hz hz' he h₁' h₂' h₃' h₄' h₅' h₆' T
  obtain ⟨hw,ha',hb'⟩ := hf _ hz _ hz'
  have ht (z' : ℕ → Ω) (h : z' = z.1 ∨ z' = z.2) (hs : z' ∈ (h₀).safe (obs)) :
      T z' = d.lensFirstEntry e hσ V p z' := by
    unfold T shortRowEntry
    rw [d.runningRow_block]
    change Reading.shortReport (obsA).positive hσ (d.pointRow e (Nat.zero_le _) X z') p = _
    rcases h with rfl | rfl
    · rw [((ha' hs).2 p).2 0 (Nat.zero_le _),Finset.Ico_self,Finset.sum_empty,add_zero]
      rfl
    rw [((hb' hs).2 p).2 0 (Nat.zero_le _),Finset.Ico_self,Finset.sum_empty,add_zero]
    rfl
  change ‖T z.1-T z.2‖ ≤ _
  rw [ht _ (Or.inl rfl) h₅',ht _ (Or.inr rfl) h₆',norm_sub_rev]
  exact (hw p U hU (lt_of_not_ge hd) he h₁' h₂' h₃' h₄' h₅' h₆').trans_eq
    (by simp only [smul_eq_mul]; unfold Z; ring)


end Board
end Gauge
end Critical.Shield.Method.Vary
end