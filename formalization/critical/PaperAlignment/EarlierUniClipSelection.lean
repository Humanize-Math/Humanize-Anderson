import PaperAlignment.EarlierUniClipRecord

/-! Common candidate, actual bounded cell count, and simultaneous compact replay in both environments. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniClipSelectionUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {c₀ : ℕ} {err : (ℕ → Ω) → ℝ}
def UniVisible (d : Board s w N θ M) (hi : i ≤ endIndex) (e : s.Shot y) (X : TangentV)
    (v : ℕ → Ω) {hσ : 0 < σ} (uσ : σ ≤ 1/100) (p : PT) (rule : BriefRule q hσ)
    (a : EarlierDrift) (n f c : ℕ) (δ₀ P H : ℝ) :=
  (∀ x, d.ChangeCells i hi X y n x v) ∧ d.UniRecord hi e X v uσ p rule a f c δ₀ P H

theorem uni_visible {hi : i ≤ endIndex} {e : s.Shot y} {Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}
    (hp : UniPolynomial rule b₀ a g uσ P₀ B₀ A f j c₀)
    (h : d.UniFarAt hi e X uσ rule a n f δ₀ P₀ p v Z₀ Z₁ Z₂ Z₃ Z₄ Z₅)
    (he : Z₅+Z₃+(2*(briefGain q hσ uσ*(P₀*Z₁+Z₂)) + 2*(briefGain q hσ uσ*P₀)*Z₄) ≤ Y) :
    d.UniVisible hi e X v uσ p rule a n f c₀ δ₀ P₀ Y :=
  ⟨h.1.1.2.1,uni_record hp h he⟩

def UniClipCommon (d : Board s w N θ M) (hk : k < endIndex) (e : s.Shot y) (X : TangentV)
    {hσ : 0 < σ} (uσ : σ ≤ 1/100) (g : BriefRule q hσ) (a : EarlierDrift)
    (n c : ℕ) (Z δ₀ P : ℝ) (D D' : Set (ℕ → Ω)) (err : (ℕ → Ω) → ℝ) :=
  ∃ P₀ : (ℕ → Ω) → Prop, (∀ᵐ z ∂ν₀, P₀ z) ∧
  ∀ z z', P₀ z → P₀ z' → z ∈ d.good → z' ∈ d.good →
    z ∉ D → z' ∉ D → z ∉ D' → z' ∉ D' →
    ∀ p : PT, ∃ j : Fin (2*(2*n)+1),
      let i := candidate θ (chosenPower Z) k j
      let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) j.val).trans hk.le
      let f := largePower θ (chosenPower Z) (2*n)
      Real.exp y/(n₀)^f ≤ rad i ∧ rad i ≤ Real.exp y/(n₀)^Z ∧
      ∀ v, v = z ∨ v = z' → d.UniVisible hi e X v uσ p g a n f c δ₀ P (err v)

theorem uni_clip_common {hk : k < endIndex} {e : s.Shot y}
    (hp : UniPolynomial rule b₀ a g uσ P₀ B₀ A (dep) j c₀)
    (h : d.UniFarCommon hk e X uσ rule a n Z δ₀ P₀ Λ Λ' E₀ E₁ E₂ Y₀ Y₃ Y₄)
    (he : ∀ v, Y₄ v+Y₀ v+(2*(briefGain q hσ uσ*(P₀*E₁ v+E₂ v)) + 2*(briefGain q hσ uσ*P₀)*Y₃ v) ≤ err v) :
    d.UniClipCommon hk e X uσ rule a n c₀ Z δ₀ P₀ Λ Λ' err := by
  obtain ⟨S,hS,hs⟩ := h
  refine ⟨S,hS,?_⟩
  intro z z' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ p
  obtain ⟨j,hl,hu,hv⟩ := hs z z' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ p
  exact ⟨j,hl,hu,fun v hor => uni_visible hp (hv v hor).1 (he v)⟩

def UniClipTwins (d : Board s w N θ M) (hk : k < endIndex) (e : s.Shot y) (X : TangentV)
    (hσ : 0 < σ) (uσ : σ ≤ 1/100) (rule : BriefRule q hσ) (b₀ a g : EarlierDrift)
    (n c : ℕ) (Z P B δ₀ δ χ D₅ : ℝ) (Λ Λ' Λ'' : Set (ℕ → Ω))
    (err : (ℕ → Ω) → ℝ) :=
  ∀ (p : PT) {U : ℝ}, D₅*Real.exp y ≤ U → dist p.1 p.2 ≤ U/960 →
    ∀ᵐ z ∂twins W (testing U p.1), z.1 ∈ d.good → z.2 ∈ d.good →
      z.1 ∉ Λ → z.2 ∉ Λ → z.1 ∉ Λ' → z.2 ∉ Λ' → z.1 ∉ Λ'' → z.2 ∉ Λ'' →
      ∃ j : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k j
        let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) j.val).trans hk.le
        let f := largePower θ (chosenPower Z) (2*n)
        Real.exp y/(n₀)^f ≤ rad i ∧ rad i ≤ Real.exp y/(n₀)^Z ∧
        d.UniVisible hi e X z.1 uσ p rule a n f c δ₀ P (err z.1) ∧
        d.UniVisible hi e X z.2 uσ p rule a n f c δ₀ P (err z.2) ∧
        d.UniRecordPair hi e X z.1 z.2 hσ uσ p b₀ a g f c B δ₀ δ
          (Real.exp (-(χ*(U/Real.exp y)))) err

def UniBoundaryCost (d : Board s w N θ M) (hk : k < endIndex) (X : TangentV) (n : ℕ)
    (Z : ℝ) (Y : (ℕ → Ω) → ℝ) :=
  ∀ᵐ v ∂ν₀, ∀ j : Fin (2*(2*n)+1),
    let i := candidate θ (chosenPower Z) k j
    let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) j.val).trans hk.le
    uniToll m A*((d.site hi).S*‖d.current hi hi X v‖) ≤ Y v

theorem uni_clip_twins {hk : k < endIndex} {e : s.Shot y}
    (hA : 10 ≤ A) (hZ : 30 ≤ Z) (hB : 0 ≤ B₀)
    (hp : UniPolynomial rule b₀ a g uσ P₀ B₀ A (dep) j c₀)
    (h : UniClipData m b₀ a g B₀ σ A (dep))
    (hx : d.UniTwins hk e X hσ uσ rule b₀ a g n Z P₀ B₀ δ₀ δ χ D₅
      Λ Λ' Λ'' E₀ E₁ E₂ E₃ Y₀ Y₃ Y₄ Y₅ Y₆)
    (hw : d.UniBoundaryCost hk X n Z Y₆)
    (he : ∀ v, Y₄ v+Y₀ v+(2*(briefGain q hσ uσ*(P₀*E₁ v+E₂ v)) + 2*(briefGain q hσ uσ*P₀)*Y₃ v) ≤ err v)
    (he' : ∀ v, uniPairError B₀ (E₁ v) (E₂ v) (E₃ v) (Y₅ v) + Y₆ v + Y₆ v ≤ err v) :
    d.UniClipTwins hk e X hσ uσ rule b₀ a g n c₀ Z P₀ B₀ δ₀ δ χ D₅ Λ Λ' Λ'' err := by
  intro p U hU hdist
  let hinfo := (OffBall.rawInfo W (testing U p.1)).le
  filter_upwards [hx p hU hdist,(Twin.first ν₀ hinfo).quasiMeasurePreserving.ae hw,
    (Twin.second ν₀ hinfo).quasiMeasurePreserving.ae hw]
    with z hf h₁ h₂ hz hz' hd hd' hw₁ hw₂ hy₁ hy₂
  obtain ⟨a₀,hal,hau,hg⟩ := hf hz hz' hd hd' hw₁ hw₂ hy₁ hy₂
  let i := candidate θ (chosenPower Z) k a₀
  have hi : i ≤ endIndex := (candidate_le _).trans hk.le
  have hr := (d.point_ratios hi e hA hZ hal hau).2
  rw [d.point_time] at hr
  exact ⟨a₀,hal,hau,uni_visible hp hg.2.1.1 (he _),uni_visible hp hg.2.2.1 (he _),
    uni_record_pair hA hB hr h hp hg (h₁ a₀) (h₂ a₀) he'⟩


end Board
end Gauge
end Critical.Shield.Method.Vary
end