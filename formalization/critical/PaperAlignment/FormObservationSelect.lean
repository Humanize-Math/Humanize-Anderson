import PaperAlignment.FormObservation

/-! The selected original sample lies in the prescribed event. Both the
sample and the operator bounds use the specified observation time. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance obsSelectFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2500000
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

variable [ζ₀ : PrefixWidth]



variable {o : ℕ → Observation Ω m} {E : ℕ → Set (ℕ → Ω)}

def EventPrice (P : ProbabilityMeasure Ω) (o : ℕ → Observation Ω m) (p : ℝ)
    (E : ℕ → Set (ℕ → Ω)) :=
  (∀ n, MeasurableSet (E n)) ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, Real.exp (-((p+e n)*(o n).a.i.length)) ≤
      (Seed.product P : Measure (ℕ → Ω)).real (E n)

def Selections (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B H : ℝ) (rates : Contact.Rates) : Prop :=
  ∀ (J : ℝ) (o : ℕ → Observation Ω m),
    Tendsto (fun n => (o n).a.i.length) atTop atTop →
    (∀ᶠ n in atTop, AdmissibleRecord W φ q m L B J (o n).a ∧ (o n).cap P φ rates J) →
    Tendsto (fun n => (o n).a.i.ε/(o n).radius) atTop (𝓝 0) →
    ∀ p : ℝ, 0 ≤ p → p < H → ∀ E, EventPrice P o p E →
    ∀ y : ℕ → UnitTorus, ∃ (ρ : ℕ → ℕ) (f : ℕ → Frame Ω m),
      StrictMono ρ ∧
      (∀ n, (f n).a = (o (ρ n)).a ∧ (f n).j+1 = (o (ρ n)).k ∧
        dist (y (ρ n)) (f n).center ≤ (o (ρ n)).radius) ∧
      let x := fun n => (o (ρ n)).x
      ∃ hx : Along f x, SelectedArc W φ L B H f x hx p (E ∘ ρ) false ∧
      ∀ (A : ℕ → Set (ℕ → Ω)) (κ γ : ℕ → ℝ),
        Tendsto κ atTop (𝓝 0) → Tendsto γ atTop (𝓝 0) →
        (∀ᶠ n in atTop, BallInput W (A n) (κ n * (o n).radius) ∧ E n ⊆ A n ∧
          Real.exp (-γ n*(o n).a.i.length)*(Seed.product P : Measure (ℕ → Ω)).real (A n) ≤
            (Seed.product P : Measure (ℕ → Ω)).real (E n)) →
        SelectedArc W φ L B H f x hx p (E ∘ ρ) true

theorem ObservationFrames.selections (hs : ObservationFrames W φ m L B H rates) :
    Selections W φ m L B H rates := by
  intro J o hl ha ht p h₀ hH E hE y
  have he := ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ha.and he)
  let ρ (n : ℕ) := n+N
  have hρ : StrictMono ρ := fun _ _ h => Nat.add_lt_add_right h _
  have hn (n) := hN (ρ n) (Nat.le_add_left _ _)
  have hi (n) := (o (ρ n)).inserted (hn n).1.1.origin (hn n).2
  let f (n) := (o (ρ n)).frame (hi n) (y (ρ n))
  let x (n) := (o (ρ n)).x
  have hj (n) : (f n).j+1 = (o (ρ n)).k := (o (ρ n)).equation (hi n) _
  have hx : Along f x := by
    intro n
    rw [hj]
    exact (o (ρ n)).onArc
  have hg (n) := (o (ρ n)).admitted (hi n) (y (ρ n)) (hn n).1.1 (hn n).1.2
  have hu : SourcePrice P f p (E ∘ ρ) := by
    obtain ⟨hm,e,he',hh⟩ := hE
    exact ⟨fun n => hm (ρ n),e ∘ ρ,he'.comp hρ.tendsto_atTop,hρ.tendsto_atTop.eventually hh⟩
  obtain ⟨h,h'⟩ := hs J f x hx (hl.comp hρ.tendsto_atTop)
    (.of_forall fun n => (hg n).1) (.of_forall fun n => (hg n).2)
    (ht.comp hρ.tendsto_atTop) p h₀ hH _ hu
  refine ⟨ρ,f,hρ,fun n => ⟨rfl,hj n,(o (ρ n)).distance (hi n) _⟩,hx,h,?_⟩
  intro A κ γ hk hg' hw
  exact h' (A ∘ ρ) (κ ∘ ρ) (γ ∘ ρ) (hk.comp hρ.tendsto_atTop)
    (hg'.comp hρ.tendsto_atTop) (hρ.tendsto_atTop.eventually hw)

end Critical.Shield.Alarm.Selection
