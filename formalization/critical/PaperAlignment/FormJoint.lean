import PaperAlignment.FormSampling
import PaperAlignment.FormBoth
import PaperAlignment.FormMarked

/-! All operator limits live on one subsequence. The countable set of
probabilistic tests may be fixed before the sample is chosen. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout OffBall Method
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {X : ℕ → Space Ω → ℕ → ℝ} {E : ℕ → Set (Space Ω)}
  {F : ℕ → EuclideanRealL2} {H M p : ℝ}
  {hr : ∀ n, (v n).p.Origin W φ L B}
  {bad : ℕ → ℕ → Set (Space Ω)} {ρ : ℕ → ℕ} {ω : ℕ → Space Ω}
  {α γ : ℝ} {h : EuclideanRealL2}

structure JointOperators (hr : ∀ n, (v n).p.Origin W φ L B)
    {α γ : ℝ} (ha : 0 < α) (hc : 0 < γ) (ρ : ℕ → ℕ) (ω : ℕ → Space Ω) where
  x : Series (v ∘ ρ) ω
  both : x.Both (fun n => (hr (ρ n)).regular)
  T : ℕ → RealOp
  D : ℕ → RealOp
  potential : ∀ j f g,
    Tendsto (fun n => ⟪x.observed ha j n f,g⟫_ℝ) atTop (𝓝 ⟪T j f,g⟫_ℝ)
  marked : ∀ j f g,
    Tendsto (fun n => ⟪x.perturbed hc.le f (j,n),x.perturbed hc.le g (j,n)⟫_ℝ)
      atTop (𝓝 ⟪f,D j g⟫_ℝ)

theorem Sample.extract (a : Sample hr F X bad E ρ ω h)
    (hl : Tendsto (length v) atTop atTop)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) (ha : 0 < α) (hc : 0 < γ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Nonempty (JointOperators hr ha hc (ρ ∘ σ) (ω ∘ σ)) := by
  obtain ⟨t,ht,⟨x⟩⟩ := select_series (b := v ∘ ρ) (fun n => hr (ρ n)) ω
  have hm := (a.sub ht).mono.tendsto_atTop
  have h₀ : ∀ n, (v (ρ (t n))).p.Origin W φ L B := fun n => hr _
  have hp : Tendsto (fun n => (windows (v ∘ ρ ∘ t) (ω ∘ t) n).L) atTop atTop := by
    simpa only [one_div] using Visit.period (b := v ∘ ρ ∘ t)
      (hl.comp hm) (fun n => (h₀ n).high)
  obtain ⟨r,T,hr',hT⟩ := x.observe h₀ hp (hj.comp hm) ha
  have ht' := hr'.tendsto_atTop
  obtain ⟨s,D,hs,hD⟩ := (x.sub hr').select_marks (fun n => h₀ (r n))
    ((hj.comp hm).comp ht') (hp.comp ht') hc
  obtain ⟨u,hu,⟨hb⟩⟩ := ((x.sub hr').sub hs).select_both
    (fun n => (h₀ (r (s n))).regular) (((hj.comp hm).comp ht').comp hs.tendsto_atTop)
  exact ⟨((t ∘ r) ∘ s) ∘ u,((ht.comp hr').comp hs).comp hu,
    ⟨⟨((x.sub hr').sub hs).sub hu,hb,T,D,
    fun j f g => ((hT j f g).comp hs.tendsto_atTop).comp hu.tendsto_atTop,
    fun j f g => (hD j f g).comp hu.tendsto_atTop⟩⟩⟩

end Critical.Shield.Alarm