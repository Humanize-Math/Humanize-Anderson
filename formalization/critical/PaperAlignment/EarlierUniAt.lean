import PaperAlignment.EarlierUniAssemble

/-! Full signed integral at the chosen earlier boundary and in the actual expansion of all later rows. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniAtUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local notation "EP" => Op × Input × (ℕ → Op)
local notation "CRow" => C(UnitTorus,ℝ)
local notation "obs" => s.grid.firstFace y
local notation "n₀" => (⌊A⌋₊:ℝ)
variable {v : ℕ → Ω} {X : TangentV} {O : EP}
variable {σ : ℝ} {a : EarlierDrift} {x : UnitTorus} {p : PT}
open SignedKernel

variable {hσ : 0 < σ} {uσ : σ ≤ 1/100} {g : BriefRule q hσ} {δ₀ ξ G : ℝ} {M₀ M₁ M₂ : PT → ℂ}


def UniAt (hi : i ≤ endIndex) (e : s.Shot y) (X : TangentV) {hσ : 0 < σ}
    (uσ : σ ≤ 1/100) (g : BriefRule q hσ) (a : EarlierDrift) (n f : ℕ) (δ₀ G : ℝ)
    (p : PT) (v : ℕ → Ω) (E₀ E₁ E₂ Y₀ Y₁ Y₂ : ℝ) :=
  let c := briefGain q hσ uσ
  let K := d.uniKernel hi e v uσ g a f δ₀ G p
  let W := d.uniMajorant hi y uσ g a f G p
  let F (u : PT) := d.briefWarmEntry hσ hi X u v
  let I := ∫ u, K u*F u ∂ν₂
  let Y := Y₂+Y₀+(2*(c*(G*E₁+E₂)) + 2*(c*G)*Y₁)
  d.BriefLocalAt hi e X uσ g a n f G p v E₀ E₁ E₂ Y₀ Y₁ ∧
  d.UniCertificate hi e v uσ g a f δ₀ G p K ∧
  Integrable K ν₂ ∧ (∀ u, ‖K u‖ ≤ W u) ∧
  (∀ u, K u ≠ 0 → u ∈ stripBox p (A^3*(A^3*Real.exp y)) ∨
    u ∈ stripBox (p.2,p.2) (A^3*(A^3*Real.exp y))) ∧
  Integrable W ν₂ ∧ (∫ u, W u ∂ν₂) ≤ uniMass g a uσ G A f ∧
  ‖d.shortPointOld e hσ hi X v p - d.shortJumpEdge e hσ hi X v p - I‖ ≤ Y ∧
  ∀ l : ℕ, i ≤ l → ∀ hl : l ≤ endIndex,
    ‖d.shortRowEntry hσ hl X e.bound e.arc p v -
       (I + d.shortAnnularEntry hσ e i l X p v)‖ ≤ Y

variable {d} {e}

theorem uni_at {hi : i ≤ endIndex} {e : s.Shot y} {E₀ E₁ E₂ Y₀ Y₁ Y₂ : ℝ}
    (h : d.UniCertificate hi e v uσ g a f δ₀ G p (d.uniKernel hi e v uσ g a f δ₀ G p))
    (hA : 10 ≤ A) (hG : 0 ≤ G) (hr : (Real.exp y)^2/(d.site hi).S ≤ A^(f*2))
    (hloc : d.BriefLocalAt hi e X uσ g a n f G p v E₀ E₁ E₂ Y₀ Y₁)
    (h₁ : d.EarlierProbeState (y:=y) i hi X v)
    (h₂ : d.BriefWarmReserve hi X y a δ₀ (Room.focusedExponent m) v E₁)
    (h₃ : d.mildMist hσ uσ y hi X v ≤ E₂)
    (h₄ : Hermitian (Reading.shortReport (d.site hi).positive hσ (d.current hi hi X v)))
    (hy₀ : briefLocalTail g.hκ ((stripPulse g.hκ*g.L)^2) A σ (f*2*7+6) *
      ((d.site hi).S * ‖d.current hi hi X v‖) ≤ Y₀)
    (hy₁ : briefLocalTail a.hκ (stripWarmFactor a.hκ a.L (Real.exp (2*a.κ))) A σ (f*2*9+42) *
      ((d.site hi).S * ‖d.current hi hi X v‖) ≤ Y₁)
    (hy₂ : pulseLoss (d.point e).S (d.site hi).S (g.L*A^2) A g.γ*
      ((d.site hi).S*‖d.current hi hi X v‖) ≤ Y₂) :
    d.UniAt hi e X uσ g a n f δ₀ G p v E₀ E₁ E₂ Y₀ Y₁ Y₂ := by
  obtain ⟨hb,hk,hs⟩ := uni_certificate_bounds h
  obtain ⟨hw,hm⟩ := uni_mass_bound (g:=g) (a:=a) (p:=p) (uσ:=uσ) hA hG hr
  have he := uni_signed_earlier h hA hG hr h₁ h₂ h₃ h₄ hy₀ hy₁ hy₂
  refine ⟨hloc,h,hb,hk,hs,hw,hm,he,?_⟩
  intro l hil hl
  obtain ⟨_,_,_,_,_,_,_,hrow⟩ := hloc.1
  rw [hrow l hil hl,add_sub_add_right_eq_sub]
  exact he


end Board
end Gauge
end Critical.Shield.Method.Vary
end