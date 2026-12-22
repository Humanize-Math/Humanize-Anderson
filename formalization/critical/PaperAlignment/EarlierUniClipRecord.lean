import PaperAlignment.EarlierUniClipPrices
import PaperAlignment.EarlierUniClipReplay
import PaperAlignment.EarlierUniClipErrors

/-! One common finite set of boundary cells and a simultaneous estimate for both sampled environments. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniClipRecordUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem UniClipReplay.enlarge {hi : i ≤ endIndex} {e : s.Shot y} {H H' : ℝ}
    (h : d.UniClipReplay hi e X hσ p v K₀ H) (h' : H ≤ H') :
    d.UniClipReplay hi e X hσ p v K₀ H' :=
  ⟨h.1.trans h',fun l hil hl => (h.2 l hil hl).trans h'⟩

def UniRecord (d : Board s w N θ M) (hi : i ≤ endIndex) (e : s.Shot y) (X : TangentV)
    (v : ℕ → Ω) {hσ : 0 < σ} (uσ : σ ≤ 1/100) (p : PT) (rule : BriefRule q hσ)
    (a : EarlierDrift) (f c : ℕ) (δ₀ P H : ℝ) :=
  let K := d.uniFarKernel hi e v uσ rule a f δ₀ P p
  let W₀ := d.uniMajorant hi y uσ rule a f P p
  d.UniCompact hi c K K W₀ 0 ∧
  d.UniRemote hi y uσ rule a f P p K ∧
  d.UniClipReplay hi e X hσ p v K H

theorem uni_record {hi : i ≤ endIndex} {e : s.Shot y} {Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}
    (hp : UniPolynomial rule b₀ a g uσ P₀ B₀ A f j c₀)
    (h : d.UniFarAt hi e X uσ rule a n f δ₀ P₀ p v Z₀ Z₁ Z₂ Z₃ Z₄ Z₅)
    (he : Z₅+Z₃+(2*(briefGain q hσ uσ*(P₀*Z₁+Z₂)) + 2*(briefGain q hσ uσ*P₀)*Z₄) ≤ Y) :
    d.UniRecord hi e X v uσ p rule a f c₀ δ₀ P₀ Y := by
  obtain ⟨hb,_,hr,hk,h₁,h₂,hw,hm,h₃,h₄⟩ := h
  refine ⟨uni_compact hb hk hk hw (hm.trans hp.1) ?_ ?_ hp.2.2.1,hr,
    h₃.trans he,fun l hil hl => (h₄ l hil hl).trans he⟩
  · intro u
    exact ⟨h₁ u,h₁ u,by rw [sub_self,norm_zero,zero_mul]⟩
  intro u hu
  exact h₂ u (hu.elim id id)

def uniClipped (d : Board s w N θ M) (hi : i ≤ endIndex) (e : s.Shot y)
    (z z' : ℕ → Ω) (hσ : 0 < σ) (uσ : σ ≤ 1/100) (p : PT) (b₀ a g : EarlierDrift)
    (f : ℕ) (B δ₀ δ E : ℝ) : Duo :=
  let K := d.uniMatched hi e z z' hσ uσ p b₀ a g f B δ₀ δ E
  let Z := uniBox A (Real.exp y) p
  (Z.indicator K.1,Z.indicator K.2)

def UniRecordPair (d : Board s w N θ M) (hi : i ≤ endIndex) (e : s.Shot y) (X : TangentV)
    (z z' : ℕ → Ω) (hσ : 0 < σ) (uσ : σ ≤ 1/100) (p : PT) (b₀ a g : EarlierDrift)
    (f c : ℕ) (B δ₀ δ E : ℝ) (err : (ℕ → Ω) → ℝ) :=
  let K := d.uniClipped hi e z z' hσ uσ p b₀ a g f B δ₀ δ E
  let W₀ := d.uniPairWeight hi y b₀ a g f B p
  d.UniCompact hi c K.1 K.2 W₀ E ∧
    d.UniClipReplay hi e X hσ p z K.1 (err z) ∧ d.UniClipReplay hi e X hσ p z' K.2 (err z')

theorem uni_record_pair {hi : i ≤ endIndex} {e : s.Shot y}
    (hA : 10 ≤ A) (hB : 0 ≤ B₀) (hr : (Real.exp y)^2/(d.site hi).S ≤ A^(f*2))
    (h : UniClipData m b₀ a g B₀ σ A f)
    (hp : UniPolynomial rule b₀ a g uσ P₀ B₀ A f j c₀)
    (hx : d.UniPaired hi e X z z' hσ uσ p rule b₀ a g n f P₀ B₀ δ₀ δ E E₀ E₁ E₂ E₃ Y₀ Y₃ Y₄ Y₅ Y₆)
    (hg : uniToll m A*((d.site hi).S*‖d.current hi hi X z‖) ≤ Y₆ z)
    (hg' : uniToll m A*((d.site hi).S*‖d.current hi hi X z'‖) ≤ Y₆ z')
    (he : ∀ v, uniPairError B₀ (E₁ v) (E₂ v) (E₃ v) (Y₅ v) + Y₆ v + Y₆ v ≤ err v) :
    d.UniRecordPair hi e X z z' hσ uσ p b₀ a g f c₀ B₀ δ₀ δ E err := by
  let K := d.uniMatched hi e z z' hσ uσ p b₀ a g f B₀ δ₀ δ E
  let Z := uniBox A (Real.exp y) p
  have hm := uni_box_meas A (Real.exp y) p
  obtain ⟨hh,hz,hz'⟩ := hx
  obtain ⟨h₁,h₂,hw,hc,hk,_,_⟩ := hh
  refine ⟨uni_compact hz.1.1 (h₁.indicator hm) (h₂.indicator hm) hw
    (hc.trans hp.2.1) ?_ ?_ hp.2.2.1,?_,?_⟩
  · intro u
    obtain ⟨ht,ht',ht''⟩ := hk u
    have hu : Z.indicator K.1 u - Z.indicator K.2 u = Z.indicator (K.1-K.2) u := by
      by_cases h : u ∈ Z
      · rw [Set.indicator_of_mem h,Set.indicator_of_mem h,Set.indicator_of_mem h];rfl
      rw [Set.indicator_of_not_mem h,Set.indicator_of_not_mem h,Set.indicator_of_not_mem h,sub_zero]
    refine ⟨(norm_indicator_le_norm_self _ _).trans ht,(norm_indicator_le_norm_self _ _).trans ht',?_⟩
    change ‖Z.indicator K.1 u-Z.indicator K.2 u‖ ≤ _
    rw [hu]
    exact (norm_indicator_le_norm_self _ _).trans ht''
  · intro u hne
    by_contra hu
    exact hne.elim (fun h => h (Set.indicator_of_not_mem hu _)) (fun h => h (Set.indicator_of_not_mem hu _))
  · exact (uni_clip_replay hA hB hr h h₁ (fun u => (hk u).1) hg hz).enlarge (he z)
  exact (uni_clip_replay hA hB hr h h₂ (fun u => (hk u).2.1) hg' hz').enlarge (he z')


end Board
end Gauge
end Critical.Shield.Method.Vary
end