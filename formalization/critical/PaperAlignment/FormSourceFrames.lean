import PaperAlignment.FormSourceInput
import PaperAlignment.FormShortSpatial
import PaperAlignment.FormFrame

/-! Selection on the actual countable product of Gaussian inputs.
The reconstruction is exact at every stage used by the chosen record. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance rawInputFramesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable [ζ₀ : PrefixWidth]


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

def SourcePrice (P : ProbabilityMeasure Ω) (f : ℕ → Frame Ω m) (p : ℝ)
    (E : ℕ → Set (ℕ → Ω)) : Prop :=
  (∀ n, MeasurableSet (E n)) ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, Real.exp (-((p+e n)*(f n).a.i.length)) ≤
      (Seed.product P : Measure (ℕ → Ω)).real (E n)

def SourceRealization (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L B H : ℝ) (f : ℕ → Frame Ω m)
    (p : ℝ) (E : ℕ → Set (ℕ → Ω)) (zero : Bool) : Prop :=
  ∃ (ρ : ℕ → ℕ) (v : ℕ → Visit (supply P) (CourseRange W φ m L B)),
    StrictMono ρ ∧ (∀ n, (v n).p = (f (ρ n)).a ∧ (v n).j = (f (ρ n)).j ∧
      (v n).site.z = (f (ρ n)).center) ∧
    ∃ (X : ℕ → Set (Space Ω)) (b : ThermalChoice W φ v H p X),
      (zero = true → b.profile = 0) ∧ Nonempty b.Spatial ∧
      ∃ z : ℕ → ℕ → Ω, ∀ n, z n ∈ E (ρ (b.σ (b.selected.ρ n))) ∧
        ∀ k ≤ (b.records n).j,
          let a := (b.records n).p
          m.data W φ a.i a.r k (restore W (z n)) = m.data W φ a.i a.r k (b.selected.ω n)

def SourceFrames (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B H : ℝ)
    (rates : Contact.Rates) : Prop :=
  ∀ (J : ℝ) (f : ℕ → Frame Ω m), Tendsto (fun n => (f n).a.i.length) atTop atTop →
    (∀ᶠ n in atTop, (f n).admitted W φ L B J rates) →
    Tendsto (fun n => (f n).a.i.ε/(f n).radius) atTop (𝓝 0) →
    ∀ p : ℝ, 0 ≤ p → p < H → ∀ E, SourcePrice P f p E →
      SourceRealization W φ L B H f p E false ∧
      ∀ (A : ℕ → Set (ℕ → Ω)) (κ γ : ℕ → ℝ),
        Tendsto κ atTop (𝓝 0) → Tendsto γ atTop (𝓝 0) →
        (∀ᶠ n in atTop, BallInput W (A n) (κ n * (f n).radius) ∧ E n ⊆ A n ∧
          Real.exp (-γ n*(f n).a.i.length)*(Seed.product P : Measure (ℕ → Ω)).real (A n) ≤
            (Seed.product P : Measure (ℕ → Ω)).real (E n)) →
        SourceRealization W φ L B H f p E true

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem PaperPrefixAt.source_frames (hp : PaperPrefixAt W φ m L B T rates)
    (hs : ShortSpatialAt W φ m L B H rates) : SourceFrames W φ m L B H rates := by
  intro J f hl ha ht p h₀ hH E hE
  obtain ⟨_,_,h⟩ := hp (show (0:ℝ) < 1/16 by norm_num) le_rfl J 1 le_rfl
  have hw : ∀ᶠ n in atTop, (f n).admitted W φ L B J rates ∧
      priorSafe (f n).a P ((f n).j+1) := by
    filter_upwards [ha,hl.eventually h] with n hn hm
    exact ⟨hn,((hm (f n).a rfl hn.1 ((f n).j+1) (f n).inside).1 hn.2).1⟩
  obtain ⟨ρ,hr,hu⟩ := extraction_of_frequently_atTop hw.frequently
  let v (n : ℕ) := (f (ρ n)).visit (hu n).1.1.origin (hu n).2
  let w (n : ℕ) := Classical.choice (input_map W φ (v n))
  let X (n : ℕ) := (w n).realized (E (ρ n))
  have hprob n : (supply P).real (X n) = (ν₀).real (E (ρ n)) := (w n).prob (hE.1 _)
  have hprice : AtCost v p X := by
    obtain ⟨e,he,hb⟩ := hE.2
    intro a ha'
    suffices hx : ∀ᶠ n in atTop, Real.exp (-a*(f n).a.i.length) ≤ (ν₀).real (E n) by
      filter_upwards [hr.tendsto_atTop.eventually hx] with n hn
      rw [hprob]
      exact hn
    filter_upwards [hb,he.eventually (gt_mem_nhds (sub_pos.mpr ha'))] with n hn he'
    refine le_trans (Real.exp_le_exp.mpr ?_) hn
    rw [neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith only [he']) (f n).a.i.length_pos.le)
  obtain ⟨⟨b,hb⟩,hc⟩ := hs J v (hl.comp hr.tendsto_atTop) (.of_forall fun n => (hu n).1)
    (ht.comp hr.tendsto_atTop) p h₀ hH X hprice
  have realize (b : ThermalChoice W φ v H p X) (zero : Bool)
      (hz : zero = true → b.profile = 0) (ht' : Nonempty b.Spatial) :
      SourceRealization W φ L B H f p E zero :=
    ⟨ρ,v,hr,fun _ => ⟨rfl,rfl,rfl⟩,X,b,hz,ht',
      fun n => (w (b.σ (b.selected.ρ n))).read (b.selected.ω n),fun n => b.selected.event n⟩
  refine ⟨realize b false (by simp) hb,?_⟩
  intro A κ γ hk hg hx
  let k n := inputRadius φ m (L+1) B (κ (ρ n)) (v n).p.i.ε (v n).radius
  have hk' : Tendsto k atTop (𝓝 0) :=
    inputRadius_limit φ m (L+1) B (ε := fun n => (v n).p.i.ε) (r := fun n => (v n).radius)
      (ht.comp hr.tendsto_atTop) (hk.comp hr.tendsto_atTop)
  obtain ⟨c,hc₀,hh⟩ := hc (fun n => (w n).read ⁻¹' A (ρ n)) k (γ ∘ ρ) hk'
    (hg.comp hr.tendsto_atTop) (by
      filter_upwards [hr.tendsto_atTop.eventually hx] with n hn
      refine ⟨(w n).shield (v n).allowed hn.1,fun z hz => hn.2.1 hz.1,?_⟩
      rw [hprob,(w n).preserved.measureReal_preimage hn.1.measurable.nullMeasurableSet]
      exact hn.2.2)
  exact realize c true (fun _ => hc₀) hh

end Critical.Shield.Alarm.Selection
