import PaperAlignment.EarlierBriefSeries
import PaperAlignment.EarlierBriefScoreConstruct

/-! Exact forward replay with local residual bounds and a common signed operator formula. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierBriefReplayUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {σ J₀ C₀ δ₀ ξ F G Z : ℝ} {a : EarlierDrift}
variable {hσ : 0 < σ} {g : BriefRule q hσ} {v : ℕ → Ω} {p : PT}

private theorem brief_residual_reverse {I J K : ℂ} {Y T c u : ℝ}
    (hI : ‖I-J‖ ≤ Y) (hK : ‖I-K‖ ≤ Y) (hT : |c*T + J.re + c*u| ≤ 2*Y) :
    |c*T - (-K.re - c*u)| ≤ 4*Y := by
  have h₁ := abs_le.mp ((Complex.abs_re_le_norm (I-J)).trans hI)
  have h₂ := abs_le.mp ((Complex.abs_re_le_norm (I-K)).trans hK)
  rw [Complex.sub_re] at h₁ h₂
  have h₃ := abs_le.mp hT
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃]

variable {d} {e}

theorem brief_residual_bound {hi : i ≤ endIndex} {hj : j < s.grid.k}
    {X : TangentV} {Y : ℝ} {u : UnitTorus}
    (h : d.BriefScoreAt hi hσ a n v hj u X Y)
    (l : Fin (m.probes (Real.sqrt (s.grid.t (j+1)))).m) :
    |d.briefResidual hi hσ a n v hj X u l| ≤ 4*Y := by
  have hu : d.BriefScoreKernel hi hσ a n v hj u := by
    intro l f
    obtain ⟨V,hV,hv,_⟩ := h l
    exact ⟨V,hV,hv⟩
  have hk := (brief_leg_chosen hu l).2
  obtain ⟨V,hV,hv,hY,hh⟩ := h l
  let T := d.current hi hi X v
  have hI := (hv T).trans hY
  have hK := (hk T).trans hY
  unfold briefResidual briefScore
  unfold briefWarmEntry at hh ⊢
  simp_rw [d.strip_row] at hh ⊢
  exact brief_residual_reverse hI hK hh

/-- The selected signed table reconstructs the complete earlier contribution
through the pre-change masks. Only the residuals and the boundary data
vary with the tested velocity. -/
def BriefReplayAt (d : Board s w N θ M) (hi : i ≤ endIndex) (e : s.Shot y) (X : TangentV)
    {hσ : 0 < σ} (uσ : σ ≤ 1/100) (g : BriefRule q hσ) (a : EarlierDrift)
    (n f : ℕ) (P : ℝ) (p : PT) (v : ℕ → Ω) (E₀ E₁ E₂ Y₀ Y₁ Y₂ : ℝ) :=
  let r := Real.exp y
  let c := scaling w A (r₀) X
  let F := fun z => d.briefWarmEntry hσ hi X z v
  let E := fun l (hl : l < s.grid.k) => d.briefResidual hi hσ a (f*2) v hl X
  let S := d.briefSeries hi hσ a (f*2) v c F E
  let m₀ := s.grid.firstFace y
  let b := d.site hi
  let V := fun x => Shot.returned (d.point e) b v (Shot.shortNormal (d.point e) hσ x)
  let D := briefUnit g A (f*2)
  let B := pulseLoss (d.point e).S b.S (g.L*A^2) A g.γ
  d.BriefLocalAt hi e X uσ g a n f P p v E₀ E₁ E₂ Y₀ Y₁ ∧
  (∀ l ≤ m₀, S l = d.earlierFrozenPrefix hi X v l) ∧
  (∀ j ∈ Finset.Ico (ind i) m₀, d.EarlierLit p.2 y v v j →
    ∀ hj : j < s.grid.k, ∀ u, dist u p.2 ≤ A^3*r → ∀ l,
      d.BriefLegCert hi hσ a (f*2) v hj u l (d.briefLeg hi hσ a (f*2) v hj u l) ∧
      |E j hj u l| ≤ 4*E₁) ∧
  ∃ K : PT → ℂ, StripKernel p r g.κ (D/r^8) K ∧
    (∀ T : Op,
    ‖(((d.point e).S^3*b.base^2:ℝ):ℂ)*⟪V p.1,T (V p.2)⟫_ℂ -
      ∫ u, K u * Reading.shortReport b.positive hσ T u ∂ν₂‖ ≤ B*(b.S*‖T‖)) ∧
    ∀ l : ℕ, i ≤ l → ∀ hl : l ≤ endIndex,
    ‖d.shortRowEntry hσ hl X e.bound e.arc p v -
       ((∫ u, K u * F u ∂ν₂) -
         Reading.shortJump (d.point e) hσ v (-c • S m₀) p + d.shortAnnularEntry hσ e i l X p v)‖ ≤ Y₂

theorem brief_replay_at {hi : i ≤ endIndex} {X : TangentV} {uσ : σ ≤ 1/100}
    {E₀ E₁ E₂ Y₀ Y₁ Y₂ : ℝ}
    (h : d.BriefLocalAt hi e X uσ g a n f G p v E₀ E₁ E₂ Y₀ Y₁)
    (hh : d.BriefSignedOld hi e g (f*2) p v)
    (hY : pulseLoss (d.point e).S (d.site hi).S (g.L*A^2) A g.γ*
          ((d.site hi).S*‖d.current hi hi X v‖) ≤ Y₂)
    (hs : ∀ l ∈ Finset.Ico (ind i) (s.grid.firstFace y), d.EarlierLit p.2 y v v l →
          ∀ hl : l < s.grid.k, ∀ u, dist u p.2 ≤ A^3*Real.exp y →
            d.BriefScoreAt hi hσ a (f*2) v hl u X E₁) :
    d.BriefReplayAt hi e X uσ g a n f G p v E₀ E₁ E₂ Y₀ Y₁ Y₂ := by
  obtain ⟨K,hK,hk⟩ := hh
  refine ⟨h,fun l hl => d.brief_series_exact hi hσ a (f*2) v X (hl.trans e.bound),
    ?_,K,hK,hk,?_⟩
  · intro j hj h₁ hj₁ u hu l
    have h₀' := hs j hj h₁ hj₁ u hu
    refine ⟨brief_leg_chosen ?_ l,brief_residual_bound h₀' l⟩
    intro l f
    obtain ⟨V,hV,hv,_⟩ := h₀' l
    exact ⟨V,hV,hv⟩
  intro l hil hl
  obtain ⟨_,_,_,_,_,_,_,he⟩ := h.1
  rw [he l hil hl,d.brief_series_exact hi hσ a (f*2) v X e.bound]
  unfold shortJumpEdge jumpOperator changeSum earlierFrozenPrefix
  rw [add_sub_add_right_eq_sub,sub_sub_sub_cancel_right]
  unfold briefWarmEntry
  simp_rw [d.strip_row]
  rw [d.brief_old_pair]
  exact (hk (d.current hi hi X v)).trans hY

#print axioms brief_replay_at


end Board
end Gauge
end Critical.Shield.Method.Vary
end