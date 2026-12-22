import PaperAlignment.EarlierUniClipBudget

/-! Compactly supported paired integration at every subsequent level with the bare tensor left outside the coefficient comparison. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniClipReplayUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Alarm.OffBall Alarm.Selection
variable {κ G Y m₀ D δ ξ F c Z γ S U J₀ : ℝ} {w₀ z z' : ℕ → Ω} {H : Finset ℕ}
variable {b : UnitTorus} {d} {e}
local notation "jt" => s.grid.t (j+1)

variable {ω T E α C' : ℝ} {O' : EP}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))
local notation "t₀" => s.grid.t (j+1)

variable {hσ : 0 < σ} {uσ : σ ≤ 1/100} {g : EarlierDrift}
variable {δ₀ C₀ K' : ℝ} {Y₁ Y₂ : EP → ℝ}

variable {b₀ : EarlierDrift} {B₀ : ℝ} {K₀ K₁ K₂ K₃ : PT → ℂ}

variable {D₀ D₁ D₂ D₃ D₄ J₁ C₁ γ₀ χ : ℝ} {E₀ E₁ E₂ E₃ Y₀ Y₃ Y₄ Y₅ : (ℕ → Ω) → ℝ}
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "ξ₀" => Room.focusedExponent m

variable {rule : BriefRule q hσ} {P₀ : ℝ} {Y₆ : (ℕ → Ω) → ℝ}
local notation "Duo" => (PT → ℂ) × (PT → ℂ)

variable {D₅ : ℝ} {Λ Λ' Λ'' : Set (ℕ → Ω)}

theorem uni_clip_bound {hi : i ≤ endIndex} {H₀ : ℝ} (uσ : σ ≤ 1/100)
    (hA : 10 ≤ A) (hB : 0 ≤ B₀) (hr : (Real.exp y)^2/(d.site hi).S ≤ A^(f*2))
    (h : UniClipData m b₀ a g B₀ σ A f)
    (hK : Integrable K₀ ν₂) (hk : ∀ u, ‖K₀ u‖ ≤ d.uniPairWeight hi y b₀ a g f B₀ p u)
    (hg : uniToll m A*((d.site hi).S*‖d.current hi hi X v‖) ≤ H₀) :
    let F (u : PT) := d.briefWarmEntry hσ hi X u v
    let K := (uniBox A (Real.exp y) p).indicator K₀
    ‖(∫ u, K₀ u*F u ∂ν₂)-(∫ u, K u*F u ∂ν₂)‖ ≤ H₀ := by
  intro F K
  obtain ⟨hb,ha,hh,hc⟩ := h
  obtain ⟨h₃,h₄⟩ := uni_clip_mass (b₀:=b₀) (a:=a) (g:=g) (p:=p) hA hB hr
  refine uni_clip_gap uσ hK (hK.indicator (uni_box_meas _ _ _)) h₃ h₄ ?_ hc hg
  intro u
  unfold K
  by_cases hu : u ∈ uniBox A (Real.exp y) p
  · rw [Set.indicator_of_mem hu,sub_self,norm_zero]
    have h₁ := s.pos
    have h₂ := d.uni_half_size_nn hi a y
    have h₅ := d.uni_half_size_nn hi g y
    unfold uniClipWeight uniHalfEnvelope uniHalfWeight stripEnvelope
    dsimp only
    positivity
  rw [Set.indicator_of_not_mem hu,sub_zero]
  exact (hk u).trans (uni_clip_outside hA hB hb ha hh hu)

def UniClipReplay (d : Board s w N θ M) (hi : i ≤ endIndex) (e : s.Shot y) (X : TangentV)
    (hσ : 0 < σ) (p : PT) (v : ℕ → Ω) (K : PT → ℂ) (H : ℝ) :=
  let I := ∫ u, K u * d.briefWarmEntry hσ hi X u v ∂ν₂
  ‖d.shortPointOld e hσ hi X v p - d.shortJumpEdge e hσ hi X v p - I‖ ≤ H ∧
  ∀ l : ℕ, i ≤ l → ∀ hl : l ≤ endIndex,
    ‖d.shortRowEntry hσ hl X e.bound e.arc p v -
       (I + d.shortAnnularEntry hσ e i l X p v)‖ ≤ H

theorem uni_clip_replay {hi : i ≤ endIndex} {e : s.Shot y}
    (hA : 10 ≤ A) (hB : 0 ≤ B₀) (hr : (Real.exp y)^2/(d.site hi).S ≤ A^(f*2))
    (h : UniClipData m b₀ a g B₀ σ A f)
    (hK : Integrable K₀ ν₂) (hk : ∀ u, ‖K₀ u‖ ≤ d.uniPairWeight hi y b₀ a g f B₀ p u)
    (hg : uniToll m A*((d.site hi).S*‖d.current hi hi X v‖) ≤ Y₆ v)
    (hx : d.UniReplay hi e X hσ uσ rule a n f δ₀ P₀ B₀ p v K₀
        (E₀ v) (E₁ v) (E₂ v) (E₃ v) (Y₀ v) (Y₃ v) (Y₄ v) (Y₅ v) (Y₆ v)) :
    d.UniClipReplay hi e X hσ p v ((uniBox A (Real.exp y) p).indicator K₀)
      (uniPairError B₀ (E₁ v) (E₂ v) (E₃ v) (Y₅ v) + Y₆ v + Y₆ v) := by
  have hh := uni_clip_bound (hσ:=hσ) uσ hA hB hr h hK hk hg
  obtain ⟨hb,he,_⟩ := hx
  let I := ∫ u, K₀ u * d.briefWarmEntry hσ hi X u v ∂ν₂
  unfold UniClipReplay
  intro J
  have ht := dist_triangle
    (d.shortPointOld e hσ hi X v p - d.shortJumpEdge e hσ hi X v p) I J
  simp only [dist_eq_norm] at ht
  have hf := ht.trans (add_le_add he hh)
  refine ⟨hf,?_⟩
  intro l hil hl
  obtain ⟨_,_,_,_,_,_,_,hrow⟩ := hb.1.1
  rw [hrow l hil hl,add_sub_add_right_eq_sub]
  exact hf


end Board
end Gauge
end Critical.Shield.Method.Vary
end