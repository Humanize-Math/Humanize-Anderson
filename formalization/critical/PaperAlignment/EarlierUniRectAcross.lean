import PaperAlignment.EarlierUniRectRemote

/-! One signed kernel pair and one deterministic majorant for near and far comparisons. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniRectAcrossUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "n₀" => (⌊A⌋₊:ℝ)
variable {σ D γ η Z δ₀ P₀ B₀ δ χ D₅ K₂ H : ℝ} {a b₀ g : EarlierDrift}
variable {hσ : 0 < σ} {uσ : σ ≤ 1/100} {rule : BriefRule q hσ} {ρ c : ℕ}
variable {Λ Λ' Δ Δ' Δ'' : Set (ℕ → Ω)} {e} {d} {X : TangentV} {err : (ℕ → Ω) → ℝ}
variable {S : Set (ℕ → Ω)}

variable {z z' : ℕ → Ω} {U L₀ : ℝ} {p : PT}
local notation "Duo" => (PT → ℂ) × (PT → ℂ)

/-- The comparison kernel depends on the chosen observation, restart and
two samples. No trial velocity occurs in its definition. -/
def rectCouple (d : Board s w N θ M) (hi : i ≤ endIndex) (e : s.Shot y)
    (z z' : ℕ → Ω) (hσ : 0 < σ) (uσ : σ ≤ 1/100) (p : PT) (rule : BriefRule q hσ)
    (b₀ a g : EarlierDrift) (f : ℕ) (P B δ₀ δ χ U : ℝ) : Duo :=
  if dist p.1 p.2 ≤ U/1920 then
    d.uniClipped hi e z z' hσ uσ p b₀ a g f B δ₀ δ (Real.exp (-(χ/2*(U/Real.exp y))))
  else
    (d.uniFarKernel hi e z uσ rule a f δ₀ P p,d.uniFarKernel hi e z' uσ rule a f δ₀ P p)

def rectDominating (d : Board s w N θ M) (hi : i ≤ endIndex) (y : ℝ) (uσ : σ ≤ 1/100)
    (p : PT) (rule : BriefRule q hσ) (b₀ a g : EarlierDrift) (f : ℕ) (P B U : ℝ) :=
  if dist p.1 p.2 ≤ U/1920 then d.uniPairWeight hi y b₀ a g f B p
  else d.uniMajorant hi y uσ rule a f P p

def RectEntry (d : Board s w N θ M) (hi : i ≤ endIndex) (e : s.Shot y) (X : TangentV)
    (z z' : ℕ → Ω) (hσ : 0 < σ) (uσ : σ ≤ 1/100) (p : PT) (rule : BriefRule q hσ)
    (b₀ a g : EarlierDrift) (f c : ℕ) (P B δ₀ δ χ U : ℝ) (err : (ℕ → Ω) → ℝ) :=
  let K := d.rectCouple hi e z z' hσ uσ p rule b₀ a g f P B δ₀ δ χ U
  let W₀ := d.rectDominating hi y uσ p rule b₀ a g f P B U
  d.UniCompact hi (c+1) K.1 K.2 W₀ 2 ∧
    d.UniClipReplay hi e X hσ p z K.1 (err z) ∧ d.UniClipReplay hi e X hσ p z' K.2 (err z') ∧
    ∀ u : PT, dist u.1 u.2 < U/3840 →
      ‖K.1 u-K.2 u‖ ≤ 6*Real.exp (-(rectDecay rule uσ χ*(U/Real.exp y)))*W₀ u

theorem rect_entry_near {hi : i ≤ endIndex} {e : s.Shot y}
    (hA : 10 ≤ A) (hχ : 0 < χ) (hU : 0 ≤ U) (hd : dist p.1 p.2 ≤ U/1920)
    (h : d.UniRecordPair hi e X z z' hσ uσ p b₀ a g f c B₀ δ₀ δ
          (Real.exp (-(χ/2*(U/Real.exp y)))) err) :
    d.RectEntry hi e X z z' hσ uσ p rule b₀ a g f c P₀ B₀ δ₀ δ χ U err := by
  simp only [RectEntry,rectCouple,rectDominating,if_pos hd]
  obtain ⟨h₁,h₂,h₃⟩ := h
  have hh : Real.exp (-(χ/2*(U/Real.exp y))) ≤ 2 :=
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))).trans one_le_two
  refine ⟨rect_compact_relax hA hh h₁,h₂,h₃,?_⟩
  intro u _
  obtain ⟨h₄,_,h₅⟩ := h₁.2.2.2.2.1 u
  refine h₅.trans (mul_le_mul_of_nonneg_right ?_ ((norm_nonneg _).trans h₄))
  refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num : (1:ℝ) ≤ 6))
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _)
    (div_nonneg hU (Real.exp_pos y).le)))

theorem rect_entry_far {hi : i ≤ endIndex} {e : s.Shot y}
    (hA : 10 ≤ A) (hu : 1920*Real.exp y ≤ U) (hd : ¬dist p.1 p.2 ≤ U/1920)
    (h : d.UniRecord hi e X z uσ p rule a f c δ₀ P₀ (err z))
    (h' : d.UniRecord hi e X z' uσ p rule a f c δ₀ P₀ (err z')) :
    d.RectEntry hi e X z z' hσ uσ p rule b₀ a g f c P₀ B₀ δ₀ δ χ U err := by
  simp only [RectEntry,rectCouple,rectDominating,if_neg hd]
  obtain ⟨ha,hb,hc⟩ := h
  obtain ⟨ha',hb',hc'⟩ := h'
  exact ⟨rect_compact_pair hA ha ha',hc,hc',rect_remote_pair hu (lt_of_not_ge hd).le hb hb' χ⟩

/-- Uniform in the endpoint pair and comparison radius. If the boundary
tensor itself spans the distance it is left as a separate input. -/
def RectAcross (d : Board s w N θ M) (hk : k < endIndex) (e : s.Shot y) (X : TangentV)
    (hσ : 0 < σ) (uσ : σ ≤ 1/100) (rule : BriefRule q hσ) (b₀ a g : EarlierDrift)
    (n c : ℕ) (Z P₁ B δ₀ δ χ D₅ : ℝ) (S : Set (ℕ → Ω))
    (err : (ℕ → Ω) → ℝ) :=
  0 < rectDecay rule uσ χ ∧
  ∃ T : Set (ℕ → Ω), MeasurableSet T ∧ T ⊆ S ∧ (ν₀).real Tᶜ ≤ (ν₀).real Sᶜ ∧
    ∀ z ∈ T, ∀ z' ∈ T, ∀ (p : PT) {U : ℝ}, max (2*D₅) 1920*Real.exp y ≤ U →
    (dist p.1 p.2 ≤ U/1920 → rawRead W (testing U p.1) z = rawRead W (testing U p.1) z') →
     ∃ j : Fin (2*(2*n)+1),
       let i := candidate θ (chosenPower Z) k j
       let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) j.val).trans hk.le
       let f := largePower θ (chosenPower Z) (2*n)
       Real.exp y/(n₀)^f ≤ rad i ∧ rad i ≤ Real.exp y/(n₀)^Z ∧
       d.UniVisible hi e X z uσ p rule a n f c δ₀ P₁ (err z) ∧
       d.UniVisible hi e X z' uσ p rule a n f c δ₀ P₁ (err z') ∧
       d.RectEntry hi e X z z' hσ uσ p rule b₀ a g f c P₁ B δ₀ δ χ U err

theorem rect_across {hk : k < endIndex} (hA : 10 ≤ A) (hχ : 0 < χ)
    (h : d.RectPointwise hk e X hσ uσ rule b₀ a g n c Z P₀ B₀ δ₀ δ χ D₅ S err) :
    d.RectAcross hk e X hσ uσ rule b₀ a g n c Z P₀ B₀ δ₀ δ χ D₅ S err := by
  obtain ⟨T,hm,hs,hc,h⟩ := h
  refine ⟨rect_decay_pos rule uσ hχ,T,hm,hs,hc,?_⟩
  intro z hz z' hz' p U hu he
  have h₁ := (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans hu
  have h₂ := (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le).trans hu
  obtain ⟨h₃,h₄⟩ := h z hz z' hz'
  by_cases hd : dist p.1 p.2 ≤ U/1920
  · obtain ⟨j,h₅,h₆,h₇,h₈,h₉⟩ := h₄ p h₁ hd (he hd)
    exact ⟨j,h₅,h₆,h₇,h₈,rect_entry_near hA hχ ((by positivity : 0 ≤ 1920*Real.exp y).trans h₂) hd h₉⟩
  obtain ⟨j,h₅,h₆,h₇⟩ := h₃ p
  have h₈ := h₇ z (Or.inl rfl)
  have h₉ := h₇ z' (Or.inr rfl)
  exact ⟨j,h₅,h₆,h₈,h₉,rect_entry_far hA h₂ hd h₈.2 h₉.2⟩


end Board
end Gauge
end Critical.Shield.Method.Vary
end