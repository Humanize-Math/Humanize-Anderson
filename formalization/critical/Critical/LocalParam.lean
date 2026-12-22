import Critical.SiteAverage
import Critical.ScoreNoiseVersion

/-! Disintegration along the Gaussian coordinate. The map into the
original experiment is required to preserve its whole law. Fubini then
gives both cost identities for any integrable pair of observables. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory ProbabilityTheory Function Filter
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

variable {Z : Type} [MeasurableSpace Z]

structure Parametrization (ρ : Measure Z) where
  X : Type
  [space : MeasurableSpace X]
  μ : Measure X
  finite : SFinite μ
  P : X → ℝ → ℝ
  ν : Measure (X × ℝ)
  probability : IsProbabilityMeasure ν
  joint : ν = (μ.prod volume).withDensity (fun z => ENNReal.ofReal (P z.1 z.2))
  density_measurable : Measurable (uncurry P)
  density_nonneg : ∀ x t, 0 ≤ P x t
  n : ℕ
  filtration : Filtration ℕ (inferInstance : MeasurableSpace (X × ℝ))
  Y : ℕ → X × ℝ → ℝ
  U : ℕ → X × ℝ → ℝ≥0
  B : ℝ≥0
  increments : Predictable.Increments ν n filtration Y U
  variance : ∀ᵐ z ∂ν, Predictable.variance U n z ≤ (B:ℝ)
  primitive : ∀ᵐ x ∂μ, ∀ a b, a ≤ b →
    P x b - P x a = ∫ t in Set.Ioc a b, P x t * Predictable.total Y n (x,t)
  read : X × ℝ → Z
  measurable : Measurable read
  law : ν.map read = ρ
  bad : Set (X × ℝ)
  exception : MeasurableSet bad
  h : ℝ
  A : ℝ
  L : ℝ
  positive : 0 < h
  size : h*A ≤ 1
  cutoff : 0 ≤ A
  threshold : 2*(B:ℝ)+L+1 ≤ A

namespace Parametrization
variable {ρ : Measure Z} (p : Parametrization ρ)

def of_process {T X : Type} [MeasurableSpace T] [MeasurableSpace X]
    {P : Measure T} [IsProbabilityMeasure P] {μ : Measure X} [IsProbabilityMeasure μ]
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) P}
    {v B : ℝ≥0} {n : ℕ} {R : ℝ} (q : ScoreNoise.Process μ W v n R)
    (hq : q.Regular) (hb : (v:ℝ)⁻¹ + n*R^2 ≤ (B:ℝ))
    {read : X × ℝ → Z} (hm : Measurable read) (hl : q.ν.map read = ρ)
    {bad : Set (X × ℝ)} (he : MeasurableSet bad) {h A L : ℝ}
    (hh : 0 < h) (hs : h*A ≤ 1) (ha : 0 ≤ A) (ht : 2*(B:ℝ)+L+1 ≤ A) :
    Parametrization ρ where
  X := X
  μ := μ
  finite := inferInstance
  P := q.version
  ν := q.ν
  probability := q.probability
  joint := q.version_joint hq
  density_measurable := q.version_measurable
  density_nonneg := q.version_nonnegative
  n := n+1
  filtration := q.filtration
  Y := q.Y
  U := q.U
  B := B
  increments := q.increments hb
  variance := q.variance hb
  primitive := q.version_primitive hq
  read := read
  measurable := hm
  law := hl
  bad := bad
  exception := he
  h := h
  A := A
  L := L
  positive := hh
  size := hs
  cutoff := ha
  threshold := ht

section
local instance : MeasurableSpace p.X := p.space

def paid (M err : ℝ) : Prop := 2*M*p.ν.real p.bad + p.h*M*Real.exp (-p.L) ≤ err

def successful (F G : Z → ℝ) : Prop :=
  ∀ᵐ z ∂p.ν, z ∉ p.bad →
    Nonempty (Anchor (fun v => F (p.read (z.1,v))) z.2 p.h (G (p.read z)))

theorem transfer {g : p.X × ℝ → ℝ} (hg : Integrable g p.ν) :
    Integrable (fun z => p.P z.1 z.2 * g z) (p.μ.prod volume) ∧
      (∫ x, ∫ t, p.P x t * g (x,t) ∂volume ∂p.μ) = ∫ z, g z ∂p.ν := by
  letI := p.finite
  have hm : Measurable (fun z : p.X × ℝ => ENNReal.ofReal (p.P z.1 z.2)) :=
    p.density_measurable.ennreal_ofReal
  rw [p.joint] at hg ⊢
  rw [integrable_withDensity_iff_integrable_smul' hm (.of_forall fun _ =>
    ENNReal.ofReal_lt_top)] at hg
  rw [integral_withDensity_eq_integral_toReal_smul hm (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (p.density_nonneg _ _),smul_eq_mul] at hg ⊢
  exact ⟨hg,(integral_prod _ hg).symm⟩

theorem evaluate {F : Z → ℝ} (hm : Measurable F) (hi : Integrable F ρ) :
    Integrable (fun z => p.P z.1 z.2 * F (p.read z)) (p.μ.prod volume) ∧
      (∫ z, F z ∂ρ) = ∫ x, ∫ t, p.P x t * F (p.read (x,t)) ∂volume ∂p.μ := by
  rw [← p.law] at hi
  have hh := (integrable_map_measure hm.aestronglyMeasurable p.measurable.aemeasurable).mp hi
  obtain ⟨h₁,h₂⟩ := p.transfer hh
  refine ⟨h₁,?_⟩
  conv_lhs => rw [← p.law]
  exact (integral_map p.measurable.aemeasurable hm.aestronglyMeasurable).trans h₂.symm

private theorem lost {E : Set (p.X × ℝ)} (he : MeasurableSet E) :
    (∫ x, ∫ t, E.indicator (uncurry p.P) (x,t) ∂volume ∂p.μ) = p.ν.real E := by
  letI := p.probability
  have hi := (integrable_const (μ := p.ν) (1:ℝ)).indicator he
  have h := (p.transfer hi).2
  rw [integral_indicator_const _ he,smul_eq_mul,mul_one] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  by_cases hx : (x,t) ∈ E
  · simp only [Set.indicator_of_mem hx,Function.uncurry,mul_one]
  · rw [Set.indicator_of_not_mem hx,Set.indicator_of_not_mem hx,mul_zero]


theorem certificate {F G : Z → ℝ} {M err : ℝ} (hf : Measurable F) (hg : Measurable G)
    (hi : Integrable F ρ) (hj : Integrable G ρ)
    (hm : 0 ≤ M) (hc : ∀ z, F z ∈ Set.Icc (0:ℝ) M)
    (hs : ∀ z, 0 ≤ G z) (hp : p.paid M err) (hk : p.successful F G) :
    Nonempty (SiteAverage (∫ z, F z ∂ρ) (∫ z, G z ∂ρ) err) := by
  let Q (z : p.X × ℝ) := Nonempty
    (Anchor (fun v => F (p.read (z.1,v))) z.2 p.h (G (p.read z)))
  let E := {z | ¬ (z ∉ p.bad → Q z)}
  have he : p.ν E = 0 := ae_iff.mp hk
  let D := p.bad ∪ toMeasurable p.ν E
  have hd : MeasurableSet D := p.exception.union (measurableSet_toMeasurable _ _)
  have heq : p.ν.real D = p.ν.real p.bad := by
    have hh : p.ν (toMeasurable p.ν E) = 0 := (measure_toMeasurable _).trans he
    rw [Measure.real,Measure.real,show p.ν D = p.ν p.bad from
      le_antisymm ((measure_union_le _ _).trans_eq (by rw [hh,add_zero]))
        (measure_mono Set.subset_union_left)]
  obtain ⟨intG,ref⟩ := p.evaluate hg hj
  refine ⟨{
    X := p.X
    μ := p.μ
    finite := p.finite
    P := p.P
    ν := p.ν
    probability := p.probability
    joint := p.joint
    density_measurable := p.density_measurable
    density_nonneg := p.density_nonneg
    n := p.n
    filtration := p.filtration
    Y := p.Y
    U := p.U
    B := p.B
    increments := p.increments
    variance := p.variance
    primitive := p.primitive
    J := fun x t => F (p.read (x,t))
    G := fun x t => G (p.read (x,t))
    bad := D
    M := M
    h := p.h
    A := p.A
    L := p.L
    ρ := p.ν.real p.bad
    positive := p.positive
    nonnegative := hm
    size := p.size
    cutoff := p.cutoff
    threshold := p.threshold
    measurable := hf.comp p.measurable
    crude := fun _ _ => hc _
    integrable := intG
    sign := fun _ _ => hs _
    source := (p.evaluate hf hi).2
    reference := ref
    exception := hd
    rare := ((p.lost hd).trans heq).le
    good := ?_
    total := hp }⟩
  intro x t hz
  have h₀ : (x,t) ∉ p.bad := fun h => hz (Or.inl h)
  have h₁ : (x,t) ∉ E := fun h => hz (Or.inr (subset_toMeasurable _ _ h))
  exact (not_not.mp h₁) h₀

end
end Parametrization
end Critical.Shield
