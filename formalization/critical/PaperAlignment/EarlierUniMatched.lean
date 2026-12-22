import PaperAlignment.EarlierUniLocalized

/-! The choice of paired coefficients takes the samples, boundary, endpoints and testing scales as input, but no velocity. The same choice restarts all later observations. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniMatchedUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def uniMatched (d : Board s w N θ M) (hi : i ≤ endIndex) (e : s.Shot y)
    (z z' : ℕ → Ω) (hσ : 0 < σ) (uσ : σ ≤ 1/100) (p : PT) (b₀ a g : EarlierDrift)
    (f : ℕ) (B δ₀ δ E : ℝ) : Duo := by
  classical
  exact if h : ∃ K : Duo, d.UniCleanContrast hi e z z' hσ uσ p b₀ a g f B δ₀ δ E K.1 K.2 then h.choose else 0

def UniReplay (d : Board s w N θ M) (hi : i ≤ endIndex) (e : s.Shot y) (X : TangentV)
    (hσ : 0 < σ) (uσ : σ ≤ 1/100) (rule : BriefRule q hσ) (a : EarlierDrift)
    (n f : ℕ) (δ₀ P B : ℝ) (p : PT) (v : ℕ → Ω) (K : PT → ℂ) (E₀ E₁ E₂ E₃ Y₀ Y₃ Y₄ Y₅ Y₆ : ℝ) :=
  let I := ∫ u, K u * d.briefWarmEntry hσ hi X u v ∂ν₂
  let H := uniPairError B E₁ E₂ E₃ Y₅ + Y₆
  d.UniFarAt hi e X uσ rule a n f δ₀ P p v E₀ E₁ E₂ Y₀ Y₃ Y₄ ∧
  ‖d.shortPointOld e hσ hi X v p - d.shortJumpEdge e hσ hi X v p - I‖ ≤ H ∧
  ∀ l : ℕ, i ≤ l → ∀ hl : l ≤ endIndex,
    ‖d.shortRowEntry hσ hl X e.bound e.arc p v -
       (I + d.shortAnnularEntry hσ e i l X p v)‖ ≤ H

def UniPaired (d : Board s w N θ M) (hi : i ≤ endIndex) (e : s.Shot y) (X : TangentV)
    (z z' : ℕ → Ω) (hσ : 0 < σ) (uσ : σ ≤ 1/100) (p : PT) (rule : BriefRule q hσ)
    (b₀ a g : EarlierDrift) (n f : ℕ) (P B δ₀ δ E : ℝ)
    (E₀ E₁ E₂ E₃ Y₀ Y₃ Y₄ Y₅ Y₆ : (ℕ → Ω) → ℝ) :=
  let K := d.uniMatched hi e z z' hσ uσ p b₀ a g f B δ₀ δ E
  let S := fun v J => d.UniReplay hi e X hσ uσ rule a n f δ₀ P B p v J
    (E₀ v) (E₁ v) (E₂ v) (E₃ v) (Y₀ v) (Y₃ v) (Y₄ v) (Y₅ v) (Y₆ v)
  d.UniCleanContrast hi e z z' hσ uσ p b₀ a g f B δ₀ δ E K.1 K.2 ∧ S z K.1 ∧ S z' K.2

theorem uni_paired {hi : i ≤ endIndex} {e : s.Shot y}
    (h : ∃ K K' : PT → ℂ, d.UniCleanContrast hi e z z' hσ uσ p b₀ a g f B₀ δ₀ δ E K K')
    (hv : ∀ v, v = z ∨ v = z' →
      d.UniFarAt hi e X uσ rule a n f δ₀ P₀ p v (E₀ v) (E₁ v) (E₂ v) (Y₀ v) (Y₃ v) (Y₄ v) ∧
      d.UniView hi e k X (hσ:=hσ) uσ a n p v δ₀ (E₁ v) (E₂ v))
    (hf : ∀ v, v = z ∨ v = z' →
      d.BriefWarmReserve hi X y g (δ/2) (ξ₀) v (E₃ v) ∧
      d.uniOldLoss hi e b₀ X v ≤ Y₅ v ∧
      uniToll m A*((d.site hi).S*‖d.current hi hi X v‖) ≤ Y₆ v) :
    d.UniPaired hi e X z z' hσ uσ p rule b₀ a g n f P₀ B₀ δ₀ δ E E₀ E₁ E₂ E₃ Y₀ Y₃ Y₄ Y₅ Y₆ := by
  classical
  let K := d.uniMatched hi e z z' hσ uσ p b₀ a g f B₀ δ₀ δ E
  have hc : d.UniCleanContrast hi e z z' hσ uσ p b₀ a g f B₀ δ₀ δ E K.1 K.2 := by
    obtain ⟨L,J,h⟩ := h
    have hh : ∃ K : Duo, d.UniCleanContrast hi e z z' hσ uσ p b₀ a g f B₀ δ₀ δ E K.1 K.2 :=
      ⟨(L,J),h⟩
    unfold K uniMatched
    rw [dif_pos hh]
    exact hh.choose_spec
  have hr (v : ℕ → Ω) (hor : v = z ∨ v = z') (J : PT → ℂ)
      (hx : d.UniCleanResponse hi e v hσ uσ p b₀ a g B₀ δ₀ δ J) :
      d.UniReplay hi e X hσ uσ rule a n f δ₀ P₀ B₀ p v J
        (E₀ v) (E₁ v) (E₂ v) (E₃ v) (Y₀ v) (Y₃ v) (Y₄ v) (Y₅ v) (Y₆ v) := by
    obtain ⟨ha,_,_,hp,hq,hm,hh⟩ := hv _ hor
    obtain ⟨hu,hy,ht⟩ := hf _ hor
    have he := hx X hp hh _ _ _ _ _ hq hm hu hy ht
    refine ⟨ha,he,?_⟩
    intro l hil hl
    obtain ⟨_,_,_,_,_,_,_,hrow⟩ := ha.1.1
    rw [hrow l hil hl,add_sub_add_right_eq_sub]
    exact he
  exact ⟨hc,hr _ (.inl rfl) _ hc.2.2.2.2.2.1,hr _ (.inr rfl) _ hc.2.2.2.2.2.2⟩


end Board
end Gauge
end Critical.Shield.Method.Vary
end