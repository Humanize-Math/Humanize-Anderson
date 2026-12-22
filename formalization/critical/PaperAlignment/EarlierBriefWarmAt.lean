import PaperAlignment.EarlierBriefWarmRow
import PaperAlignment.EarlierBriefWarmMist

/-! An exact restart for every later row and deterministic polynomial integral bounds for the whole earlier term, including all intervening insertions. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierBriefWarmAtUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {σ F G C₀ δ₀ J₀ : ℝ} {a : EarlierDrift}
variable {hσ : 0 < σ} {g : BriefRule q hσ} {v : ℕ → Ω} {p : PT}

def BriefWarmAt (d : Board s w N θ M) (hi : i ≤ endIndex) (e : s.Shot y) (X : TangentV)
    {hσ : 0 < σ} (uσ : σ ≤ 1/100) (g : BriefRule q hσ) (a : EarlierDrift)
    (n f : ℕ) (P : ℝ) (p : PT) (v : ℕ → Ω) (E₀ E₁ E₂ : ℝ) :=
  let r := Real.exp y
  let c := briefGain q hσ uσ
  let τ := Real.exp (2*a.κ)
  let W := stripWarmKernel a.hκ (d.site hi).S r a.L τ A (A^3) (p.2,p.2)
  let Q := stripWarmFactor a.hκ a.L τ * A^(f*2*9+42) * (radialCost (show 0 < a.κ/4 from div_pos a.hκ (by norm_num)))^2
  let H := d.shortPointOld e hσ hi X v p - d.shortJumpEdge e hσ hi X v p
  let V := d.briefWarmProbe hσ hi X p.2 y a v
  let T := P*((V+E₁)/(scaling w A (r₀) X*r^2))
  d.BriefCutAt hi e X g f p v E₀ ∧
  (∀ x, d.ChangeCells i hi X y n x v) ∧
  Integrable W ν₂ ∧ (∀ u, 0 ≤ W u) ∧ (∫ u, W u ∂ν₂) ≤ Q ∧
  (∀ j ≤ s.grid.firstFace y, EarlierOn p.2 (A^2*r) (d.earlierFrozenPrefix hi X v j) T) ∧
  ‖H‖ ≤ d.briefOldProbe hi X g f p y v + c*P*V + (E₀+c*(P*E₁+E₂)) ∧
  ∀ l : ℕ, i ≤ l → ∀ hl : l ≤ endIndex,
    d.shortRowEntry hσ hl X e.bound e.arc p v = H + d.shortAnnularEntry hσ e i l X p v

variable {d} {e}

theorem brief_warm_at {hi : i ≤ endIndex} {X : TangentV} (uσ : σ ≤ 1/100)
    {E₀ E₁ E₂ : ℝ} (hA : 10 ≤ A) (hn : 1200^(2*n) ≤ A)
    (hu : Real.exp y ≤ rad (k+1)) (hJ : 1 ≤ J₀*(⌊A⌋₊:ℝ)^2)
    (hk : s.grid.firstFace y ≤ ind (k+1)) (ht : Alarm.Thermal.Slender y)
    (hw : (d.site hi).S ≤ (Real.exp y)^2) (hr : (Real.exp y)^2/(d.site hi).S ≤ A^(f*2))
    (hδ : 0 < δ₀) (hG : 0 ≤ G) (hL : 0 ≤ L)
    (hg : d.RateGates e 0 v v 0 K F G L 1 (Room.focusedExponent m))
    (hb : d.room.self_of_nhds.EarlierFocusBulk J₀ C₀ δ₀ a.L a.κ a.γ)
    (h₁ : d.room.self_of_nhds.Vacant v p.2 (A^4*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1)))
    (h₂ : d.EarlierProbeState (y:=y) i hi X v)
    (h₃ : ∀ x, d.ChangeCells i hi X y n x v)
    (h₄ : d.BriefWarmReserve hi X y a δ₀ (Room.focusedExponent m) v E₁)
    (h₅ : d.BriefCutAt hi e X g f p v E₀)
    (h₆ : d.mildMist hσ uσ y hi X v ≤ E₂)
    (he : ∀ l : ℕ, i ≤ l → ∀ hl : l ≤ endIndex, d.shortRowEntry hσ hl X e.bound e.arc p v =
      d.shortPointOld e hσ hi X v p - d.shortJumpEdge e hσ hi X v p + d.shortAnnularEntry hσ e i l X p v) :
    d.BriefWarmAt hi e X uσ g a n f (focusGrowth q.setup.M G L C₀ n) p v E₀ E₁ E₂ := by
  have ha := s.pos
  have hP : 0 ≤ focusGrowth q.setup.M G L C₀ n := by
    have := q.setup.nonneg
    unfold focusGrowth focusMultiplier focusFactor
    positivity
  have h := brief_single_chain hσ (uσ.trans (by norm_num)) hA hn hu hJ hk hw ht.1 hδ.le hG hL
    hg le_rfl (Or.inl rfl) hb h₁ h₂ (h₃ p.2) h₄
  have hh := strip_warm_mass a.hκ (d.site hi).positive (Real.exp_pos y)
    (by positivity : 0 < A^3) (Real.exp_pos (2*a.κ)).le (p.2,p.2) a.L A
  have hm := strip_warm_size_bound a.hκ (by linarith only [hA] : 1 ≤ A)
    (d.site hi).positive (Real.exp_pos (2*a.κ)).le (by positivity : 0 ≤ A^3) le_rfl hr a.L
  exact ⟨h₅,h₃,hh.1,hh.2.1,hh.2.2.trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _)),
    h.2,brief_row_payment uσ ht h₅ h₄.1 hP (h.2 _ le_rfl) h₆,he⟩

#print axioms brief_warm_at


end Board
end Gauge
end Critical.Shield.Method.Vary
end