import PaperAlignment.EarlierBriefReplay

/-! Signed recursion on the physical board, with one common earlier boundary for both samples. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierBriefReplayConstructUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {σ G Z : ℝ} {a : EarlierDrift}
variable {hσ : 0 < σ} {g : BriefRule q hσ} {v : ℕ → Ω} {p : PT}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "dep" => largePower θ (chosenPower Z) (2*n)

def BriefReplayCommon (d : Board s w N θ M) (hk : k < endIndex) (e : s.Shot y) (X : TangentV)
    {hσ : 0 < σ} (uσ : σ ≤ 1/100) (g : BriefRule q hσ) (a : EarlierDrift)
    (n : ℕ) (Z P : ℝ) (D D' : Set (ℕ → Ω)) (E₀ E₁ E₂ Y₀ Y₁ Y₂ : (ℕ → Ω) → ℝ) :=
  ∃ P₀ : (ℕ → Ω) → Prop, (∀ᵐ z ∂ν₀, P₀ z) ∧
  ∀ z z', P₀ z → P₀ z' → z ∈ d.good → z' ∈ d.good →
    z ∉ D → z' ∉ D → z ∉ D' → z' ∉ D' →
    ∀ p : PT, ∃ j : Fin (2*(2*n)+1),
      let i := candidate θ (chosenPower Z) k j
      let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) j.val).trans hk.le
      let f := largePower θ (chosenPower Z) (2*n)
      Real.exp y/(n₀)^f ≤ rad i ∧ rad i ≤ Real.exp y/(n₀)^Z ∧
      ∀ v, v = z ∨ v = z' → d.BriefReplayAt hi e X uσ g a n f P p v (E₀ v) (E₁ v) (E₂ v) (Y₀ v) (Y₁ v) (Y₂ v)

variable {D D' : Set (ℕ → Ω)} {E₀ E₁ E₂ Y₀ Y₁ Y₂ : (ℕ → Ω) → ℝ}
variable {d} {e}
theorem BriefScoreCommon.replay {hk : k < endIndex} {X : TangentV} {uσ : σ ≤ 1/100}
    (h : d.BriefScoreCommon hk e X uσ g a n Z G D D' E₀ E₁ E₂ Y₀ Y₁ Y₂) :
    d.BriefReplayCommon hk e X uσ g a n Z G D D' E₀ E₁ E₂ Y₀ Y₁ Y₂ := by
  obtain ⟨P₀,hp,h⟩ := h
  refine ⟨P₀,hp,?_⟩
  intro z z' hz hz' hgood hgood' hd hd' hw hw' p
  obtain ⟨j,hal,hau,hterms⟩ := h z z' hz hz' hgood hgood' hd hd' hw hw' p
  refine ⟨j,hal,hau,?_⟩
  intro v hor
  obtain ⟨hl,hu,hY,hs⟩ := hterms v hor
  exact brief_replay_at hl hu hY hs

open Alarm.OffBall Alarm.Selection

/-- At each active level the true score is transformed with a single
velocity-independent signed table. Forward substitution yields the tested
row and a separate, controlled residual on every local active pre-change test. -/
theorem T_earlier_signed_replay (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) {H : ℝ} (hH : 0 ≤ H) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup)
        (K : ℝ) (a : EarlierDrift) (c : ℕ → ℝ), (∀ n, 0 ≤ c n) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/5000 →
      ∀ {M : ℝ}, 0 < M → ∀ Z : ℝ, 30 ≤ Z →
      let f := largePower θ (chosenPower Z) (2*n)
      Z < (f:ℝ) ∧ ∀ {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100), ∃ g : BriefRule q hσ,
        ∀ᶠ A in atTop, ∃ s : Gauge W φ m B A,
          ∀ {x₀ : State}, Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) →
          let N := (⌊A⌋₊:ℝ)
          ∃ d : Board s (-A,x₀,0) N θ M,
          d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) ∧
          ∃ D D' : Set (ℕ → Ω),
          MeasurableSet D ∧ (ν₀).real D ≤ 2*Real.exp (-H*A) ∧
          MeasurableSet D' ∧ (ν₀).real D' ≤ 3*Real.exp (-(5*(plateDepth (frozenExponent q m.H K)).val)*A) ∧
          ∀ {k : ℕ} (hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          (⌊A⌋₊:ℝ)^(f+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
          ∃ e : s.Shot y, ∀ {a₁ b₁ : ℝ}, |a₁| ≤ A → |b₁| ≤ A → ∀ x : TangentV,
            let X := Tangent.Match.trial a₁ b₁ x₀.2.1 x
            let H := trialInput x₀.2.1 (⌊A⌋₊:ℝ) x
            ∃ E₀ E₁ E₂ Y₀ Y₁ Y₂ : (ℕ → Ω) → ℝ,
              Bound ν₀ 128 E₀ (Real.exp (-3*A)*H) ∧ Bound ν₀ 128 E₁ (Real.exp (-3*A)*H) ∧
              Bound ν₀ 128 E₂ (Real.exp (-3*A)*H) ∧ Bound ν₀ 128 Y₀ (Real.exp (-3*A)*H) ∧
              Bound ν₀ 128 Y₁ (Real.exp (-3*A)*H) ∧ Bound ν₀ 128 Y₂ (Real.exp (-3*A)*H) ∧
              d.BriefReplayCommon hk e X uσ g a n Z (c n) D D' E₀ E₁ E₂ Y₀ Y₁ Y₂ := by

  filter_upwards [T_earlier_score_transport W φ hH] with β hβ
  filter_upwards [hβ] with B hB
  obtain ⟨q,m,K,a,c,hc,h⟩ := hB
  refine ⟨q,m,K,a,c,hc,?_⟩
  filter_upwards [h] with R hR
  filter_upwards [hR] with J hJ
  obtain ⟨n,hn⟩ := hJ
  refine ⟨n,?_⟩
  intro θ hθ hθ' M hM Z hZ f
  obtain ⟨hf,hg⟩ := hn hθ hθ' hM Z hZ
  refine ⟨hf,?_⟩
  intro σ hσ uσ
  obtain ⟨g,hg⟩ := hg hσ uσ
  refine ⟨g,?_⟩
  filter_upwards [hg] with A hA
  obtain ⟨s,hs⟩ := hA
  refine ⟨s,?_⟩
  intro x₀ hx hrun N
  obtain ⟨d,hd,D,D',hD,hP,hD',hP',he⟩ := hs hx hrun
  refine ⟨d,hd,D,D',hD,hP,hD',hP',?_⟩
  intro k hk y hl hu hcut
  obtain ⟨e,he⟩ := he hk y hl hu hcut
  refine ⟨e,?_⟩
  intro a₁ b₁ ha₁ hb₁ x X H'
  obtain ⟨E₀,E₁,E₂,Y₀,Y₁,Y₂,h₀',h₁,h₂,hy₀,hy₁,hy₂,hcommon⟩ := he ha₁ hb₁ x
  exact ⟨E₀,E₁,E₂,Y₀,Y₁,Y₂,h₀',h₁,h₂,hy₀,hy₁,hy₂,hcommon.replay⟩

#print axioms T_earlier_signed_replay


end Board
end Gauge
end Critical.Shield.Method.Vary
end