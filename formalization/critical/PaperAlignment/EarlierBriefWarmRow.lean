import PaperAlignment.EarlierBriefWarmCosts
import PaperAlignment.PowerLensMildQuote

/-! The tested part before later Gaussian motions is bounded by two positive integral maps, one on the separated endpoints and one on the diagonal. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierBriefWarmRowUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {σ J₁ J₂ J₃ G C₀ : ℝ} {a : EarlierDrift}
variable {v : ℕ → Ω} {p : PT}
variable {d} {e}

def briefOldProbe (d : Board s w N θ M) (hi : i ≤ endIndex) (X : TangentV)
    {hσ : 0 < σ} (g : BriefRule q hσ) (f : ℕ) (p : PT) (y : ℝ) (v : ℕ → Ω) :=
  let r := Real.exp y
  let D := stripEnvelope p r g.κ (briefUnit g A (f*2)/r^8)
  ∫ u, D u * ‖d.briefWarmEntry hσ hi X u v‖ ∂ν₂

attribute [local fun_prop] continuous_physicalHeatVector

theorem brief_old_payment {hi : i ≤ endIndex} {X : TangentV} {hσ : 0 < σ} {g : BriefRule q hσ}
    (h : d.BriefCutAt hi e X g f p v J₁) :
    ‖d.shortPointOld e hσ hi X v p‖ ≤ d.briefOldProbe hi X g f p y v + J₁ := by
  obtain ⟨_,_,_,_,_,_,_,V,_,_,hv,hV⟩ := h
  let F (u : PT) := d.briefWarmEntry hσ hi X u v
  let D := stripEnvelope p (Real.exp y) g.κ (briefUnit g A (f*2)/(Real.exp y)^8)
  have hc : Continuous (fun u => D u * ‖F u‖) := by
    unfold F D stripEnvelope briefWarmEntry shortRowEntry Reading.shortReport physicalHeatSmoothedKernel
    fun_prop
  have hh : ‖∫ u, V u * F u ∂ν₂‖ ≤ d.briefOldProbe hi X g f p y v := by
    apply norm_integral_le_of_norm_le
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    filter_upwards with u
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hv u).1 (norm_nonneg _)
  have hm := (norm_add_le _ _).trans (add_le_add hh hV)
  change ‖(∫ u, V u * F u ∂ν₂) +
    (d.shortPointOld e hσ hi X v p - ∫ u, V u * F u ∂ν₂)‖ ≤ _ at hm
  rwa [show (∫ u, V u * F u ∂ν₂) +
    (d.shortPointOld e hσ hi X v p - ∫ u, V u * F u ∂ν₂) = d.shortPointOld e hσ hi X v p by abel] at hm

def briefGain (q : Plan β) {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100) :=
  3*(lensRawC q hσ uσ)^2

theorem brief_row_payment {hi : i ≤ endIndex} {X : TangentV} {hσ : 0 < σ} (uσ : σ ≤ 1/100)
    {g : BriefRule q hσ} (ht : Alarm.Thermal.Slender y)
    (h : d.BriefCutAt hi e X g f p v J₁)
    (hJ : 0 ≤ J₂) (hG : 0 ≤ G)
    (hu : EarlierOn p.2 (A^2*Real.exp y) (d.earlierFrozenPrefix hi X v (s.grid.firstFace y))
      (G*((d.briefWarmProbe hσ hi X p.2 y a v+J₂)/(scaling w A (r₀) X*(Real.exp y)^2))))
    (hm : d.mildMist hσ uσ y hi X v ≤ J₃) :
    let V := d.briefWarmProbe hσ hi X p.2 y a v
    let B₀ := d.briefOldProbe hi X g f p y v
    let c := briefGain q hσ uσ
    ‖d.shortPointOld e hσ hi X v p - d.shortJumpEdge e hσ hi X v p‖ ≤
      B₀+c*G*V + (J₁+c*(G*J₂+J₃)) := by
  intro V B₀ c
  have ha := s.pos
  have hV : 0 ≤ V := by
    refine integral_nonneg fun u => mul_nonneg ?_ (norm_nonneg _)
    exact (strip_warm_mass a.hκ (d.site hi).positive (Real.exp_pos y) (by positivity : 0 < A^3)
      (Real.exp_pos _).le (p.2,p.2) a.L A).2.1 u
  have hM : 0 ≤ J₃ := le_trans (by unfold mildMist;positivity) hm
  have hY : 0 ≤ G*(V+J₂)+J₃ := by positivity
  have he := mild_edge_size hσ uσ (e:=e) (p:=p) ht hY
    (jump_scaled hu (le_add_of_nonneg_right hM))
    (hm.trans (le_add_of_nonneg_left (by positivity)))
  refine (norm_sub_le _ _).trans ((add_le_add (brief_old_payment h) he).trans_eq ?_)
  unfold c briefGain B₀
  ring

#print axioms brief_row_payment


end Board
end Gauge
end Critical.Shield.Method.Vary
end