import Critical.TransitMomentControl

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitMomentReadableInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Alarm.OffBall
open Trajectory (direction LocalRay Rules stateBox)

variable [StandardBorelSpace Ω] [Nonempty Ω]
  {f n : ℕ} {R M c δ α C : ℝ} {v : State} {r : Rules} {b : ℕ → ℕ}

def Readable (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, 0 < n ∧ ∀ f : ℕ, 2 ≤ f → ∀ᶠ A in atTop,
    ReadControl W φ m B J R A f n

theorem stub_controls (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (hB : 0 < B) (hb : β ≤ 1/100000000)
    (hclip : Clipping W φ (crudePrice m+2) (B/2))
    (hcov₁ : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ M in atTop, Covered W φ m.half B J R M)
    (hcov₂ : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ M in atTop, Covered W φ m.half.half B J R M)
    (h₀ : Readable W φ m B)
    (h₁ : Readable W φ m.half B)
    (h₂ : Readable W φ m.half.half B) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ b : ℕ → ℕ, (∀ i, 0 < b i) ∧ ∀ f : ℕ, 2 ≤ f →
    ∀ᶠ N in atTop, Covered W φ m B J R N → Core W φ m B J R N →
      StubControl W φ m B J R N f b := by
  unfold Readable at h₀ h₁ h₂
  filter_upwards [hcov₁,hcov₂,h₀,h₁,h₂] with R hc₁ hc₂ hr₀ hr₁ hr₂
  filter_upwards [hc₁,hc₂,hr₀,hr₁,hr₂,eventually_gt_atTop (0:ℝ)] with J h₁ h₂ h₃ h₄ h₅ hj
  obtain ⟨k,hk,h₃⟩ := h₃
  obtain ⟨l,hl,h₄⟩ := h₄
  obtain ⟨u,hu,h₅⟩ := h₅
  let b : ℕ → ℕ := fun i => if i = 0 then k else if i = 1 then l else u
  refine ⟨b,?_,?_⟩
  · intro i
    dsimp only [b]
    split_ifs <;> assumption
  intro f hf
  exact stub_control W φ m hB hb hj hclip h₁ h₂ (h₃ f hf) (h₄ f hf) (h₅ f hf)

end Gauge
end Critical.Shield.Method.Vary
