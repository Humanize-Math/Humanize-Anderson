import PaperAlignment.FormArcStage
import PaperAlignment.FormFrame

/-! Convert both small ratios directly at the actual observation radius. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSmallSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J L T : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange} {a : Course (Space Ω) m}
  {k j : ℕ}
open Method.Vary OffBall.Source Mass.Force Scan Contact.HeatBudget MeanPath


open OffBall
variable {H p : ℝ}




local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


variable {f : ℕ → Frame Ω m} {x : ℕ → ℝ}

def Along (f : ℕ → Frame Ω m) (x : ℕ → ℝ) :=
  ∀ n, x n ∈ (f n).a.r.arc ((f n).j+1)

theorem Frame.positive (f : Frame Ω m) : 0 < f.radius := Real.sqrt_pos.mpr (f.a.r.pos _)

theorem Along.shrink {κ : ℕ → ℝ} (h : Along f x) (hk : Tendsto κ atTop (𝓝 0)) :
    Tendsto (fun n => κ n * (Real.exp (x n)/(f n).radius)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => ?_) (show Tendsto (fun n => ‖κ n‖*2) atTop (𝓝 0) by
    simpa using hk.norm.mul_const (2:ℝ))
  have hr := ArcRead.ratio (a := (f n).a) (f n).inside (h n)
  rw [norm_mul,Real.norm_of_nonneg (div_pos (Real.exp_pos (x n)) (f n).positive).le]
  exact mul_le_mul_of_nonneg_left hr.2 (norm_nonneg _)

theorem Along.separated (h : Along f x)
    (ht : Tendsto (fun n => (f n).a.i.ε/Real.exp (x n)) atTop (𝓝 0)) :
    Tendsto (fun n => (f n).a.i.ε/(f n).radius) atTop (𝓝 0) := by
  refine (h.shrink ht).congr' (.of_forall fun n => ?_)
  rw [← mul_div_assoc,div_mul_cancel₀ _ (Real.exp_pos _).ne']

variable [ζ₀ : PrefixWidth]

theorem SourceFrames.at_radius (hs : SourceFrames W φ m L B H rates)
    (h : Along f x) (hl : Tendsto (fun n => (f n).a.i.length) atTop atTop)
    (ha : ∀ᶠ n in atTop, (f n).admitted W φ L B J rates)
    (ht : Tendsto (fun n => (f n).a.i.ε/Real.exp (x n)) atTop (𝓝 0))
    (h₀ : 0 ≤ p) (hH : p < H) {E} (hE : SourcePrice P f p E) :
    SourceRealization W φ L B H f p E false ∧
      ∀ (A : ℕ → Set (ℕ → Ω)) (κ γ : ℕ → ℝ),
        Tendsto κ atTop (𝓝 0) → Tendsto γ atTop (𝓝 0) →
        (∀ᶠ n in atTop, BallInput W (A n) (κ n * Real.exp (x n)) ∧ E n ⊆ A n ∧
          Real.exp (-γ n*(f n).a.i.length)*(Seed.product P : Measure (ℕ → Ω)).real (A n) ≤
            (Seed.product P : Measure (ℕ → Ω)).real (E n)) →
        SourceRealization W φ L B H f p E true := by
  obtain ⟨hu,hv⟩ := hs J f hl ha (h.separated ht) p h₀ hH E hE
  refine ⟨hu,?_⟩
  intro A κ γ hk hg hw
  refine hv A _ γ (h.shrink hk) hg ?_
  filter_upwards [hw] with n hn
  rw [mul_assoc,div_mul_cancel₀ _ (f n).positive.ne']
  exact hn

end Critical.Shield.Alarm.Selection
