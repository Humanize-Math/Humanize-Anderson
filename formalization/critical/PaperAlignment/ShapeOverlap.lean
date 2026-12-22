import PaperAlignment.SingleRates

/-! No change of coupling or mollifier can give overlapping laws at
two distinct displacement differences, once the two families have
the same almost sure mass tests. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}

open Single

def fiber (f : ℕ → Fourier → ℝ) (a : ℝ) :=
  {x | Tendsto (fun n => f n x) atTop (𝓝 a)}

theorem measurable_fiber {f : ℕ → Fourier → ℝ} (hf : ∀ i, Measurable (f i)) (a : ℝ) :
    MeasurableSet (fiber f a) := by
  have he : fiber f a = {x | ∃ b, Tendsto (fun n => f n x) atTop (𝓝 b)} ∩
      (readLimit f ⁻¹' {a}) := by
    ext x
    constructor
    · intro hx
      exact ⟨⟨a,hx⟩,readLimit_eq hx⟩
    · rintro ⟨⟨b,hb⟩,he⟩
      change readLimit f x = a at he
      rw [readLimit_eq hb] at he
      rw [← he]
      exact hb
  rw [he]
  exact (measurableSet_exists_tendsto (l := atTop) hf).inter
    ((measurable_readLimit hf) (measurableSet_singleton a))

def ReadsMass (ν : ℝ → Law) (J : ℕ → Fourier → ℝ) (b : ℕ → ℝ) :=
  ∀ m, ∀ᵐ x ∂(ν m : Measure Fourier), Tendsto (fun k => J k x - b k) atTop (𝓝 m)

theorem overlap_limit {ν ρ : ℝ → Law} {J : ℕ → Fourier → ℝ} {a b : ℕ → ℝ}
    (hj : ∀ k, Measurable (J k)) (hν : ReadsMass ν J a) (hρ : ReadsMass ρ J b)
    {m n : ℝ} (h : ¬(ν m : Measure Fourier) ⟂ₘ (ρ n : Measure Fourier)) :
    Tendsto (fun k => b k - a k) atTop (𝓝 (m-n)) := by
  by_contra ht
  apply h
  let f := fun k x => J k x - b k
  refine ⟨fiber f n,measurable_fiber (fun k => (hj k).sub measurable_const) n,?_,
    ae_iff.mp (hρ n)⟩
  have hh : ∀ᵐ x ∂(ν m : Measure Fourier), x ∉ fiber f n := by
    filter_upwards [hν m] with x hx hx'
    apply ht
    have hg : Tendsto (fun k => J k x - b k) atTop (𝓝 n) := hx'
    exact (hx.sub hg).congr' (.of_forall fun k => by ring)
  simpa only [ae_iff,not_not,Set.setOf_mem_eq] using hh

theorem parallel {ν ρ : ℝ → Law} {J : ℕ → Fourier → ℝ} {a b : ℕ → ℝ}
    (hj : ∀ k, Measurable (J k)) (hν : ReadsMass ν J a) (hρ : ReadsMass ρ J b) :
    ∃ c : ℝ, ∀ m n : ℝ, m-n ≠ c → (ν m : Measure Fourier) ⟂ₘ (ρ n : Measure Fourier) := by
  refine ⟨limUnder atTop (fun k => b k - a k),?_⟩
  intro m n h
  by_contra hn
  exact h (overlap_limit hj hν hρ hn).limUnder_eq.symm

def waveIn (t : ℝ) (J : Fourier → ℝ) (x : Fourier) :=
  (decoderIn t (fun y => (J y,(0:ℝ))) x).1

theorem measurable_waveIn (t : ℝ) {J : Fourier → ℝ} (hj : Measurable J) :
    Measurable (waveIn t J) :=
  (measurable_decoderIn t (hj.prodMk measurable_const)).fst

theorem ReadsMass.orders {ν : ℝ → Law} {J : ℕ → Fourier → ℝ} {a : ℕ → ℝ}
    (h : ReadsMass ν J a) (hj : ∀ k, Measurable (J k)) {t : ℝ}
    (ht : ∀ m, ∀ᵐ x ∂(ν m : Measure Fourier), HasOrder t x) :
    ReadsMass (fun m => orderLaw t (ν m)) (fun k => waveIn t (J k)) a := by
  intro m
  dsimp only
  rw [orderLaw,ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff (orderSample_measurable t).aemeasurable
    (measurable_fiber (f := fun k x => waveIn t (J k) x - a k)
      (fun k => (measurable_waveIn t (hj k)).sub measurable_const) m)).mpr
  filter_upwards [h m,ht m] with x hx ht'
  change Tendsto (fun k => waveIn t (J k) (orderSample t x) - a k) atTop (𝓝 m)
  refine hx.congr' ?_
  filter_upwards with k
  change J k x - a k = (decoderIn t (fun y => (J k y,(0:ℝ))) (orderSample t x)).1 - a k
  rw [decoderIn_sample ht']

end Critical.Shape
