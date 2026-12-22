import PaperAlignment.SingleRecovery
import Critical.CommonSample
import Critical.KernelFamily

/-! Part II, §19. Transfer a single Borel decoder through the actual weighted
Fourier realization. Above order 16 use measurable extension by zero. -/
noncomputable section
namespace Critical.Single
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped ENNReal FixedMass
attribute [local instance] Critical.fourier_separable

variable {ν : ℝ → ℝ → Law} {D : Fourier → ℝ × ℝ}

def inOrder (t : ℝ) (ν : ℝ → ℝ → Law) (u m : ℝ) := orderLaw t (ν u m)

def decoderIn (t : ℝ) (D : Fourier → ℝ × ℝ) : Fourier → ℝ × ℝ :=
  if h : t ≤ 16 then D ∘ lower (sub_nonneg.mpr h)
  else Function.extend (lower (sub_nonneg.mpr (le_of_not_ge h))) D (fun _ => 0)

theorem measurable_decoderIn (t : ℝ) (hD : Measurable D) :
    Measurable (decoderIn t D) := by
  unfold decoderIn
  split
  · exact hD.comp (lower_continuous _).measurable
  · exact ((lower_continuous _).measurableEmbedding (lower_inj _)).measurable_extend
      hD measurable_const

theorem decoderIn_sample {t : ℝ} {x : Fourier} (hx : HasOrder t x) :
    decoderIn t D (orderSample t x) = D x := by
  unfold decoderIn
  split
  next h =>
    rw [Function.comp_apply, orderSample_consistent hx h, orderSample_of_le le_rfl]
    congr 1
    ext k
    simp [lower_apply, factor]
  next h =>
    rw [orderSample_of_le (le_of_not_ge h)]
    exact (lower_inj _).extend_apply _ _ _

def KernelRecovers (ν : ℝ → ℝ → Law) (D : Fourier → ℝ × ℝ) : Prop :=
  Recovers ν D ∧ Singular ν ∧
  (∀ t : ℝ, 0 < t → Recovers (inOrder t ν) (decoderIn t D) ∧ Singular (inOrder t ν)) ∧
  ∀ u m, ∀ᵐ x ∂(ν u m : Measure Fourier), ∀ t : ℝ, 0 < t →
    decoderIn t D (orderSample t x) = (u,m)

theorem Recovers.all_orders (hr : Recovers ν D)
    (hs : ∀ u m, ∀ᵐ x ∂(ν u m : Measure Fourier), ∀ t : ℝ, 0 < t → HasOrder t x) :
    KernelRecovers ν D := by
  have ha (u m) : ∀ᵐ x ∂(ν u m : Measure Fourier), ∀ t : ℝ, 0 < t →
      decoderIn t D (orderSample t x) = (u,m) := by
    filter_upwards [hr.2 u m,hs u m] with x hx hx'
    exact fun t ht => (decoderIn_sample (hx' t ht)).trans hx
  refine ⟨hr,hr.singular,?_,ha⟩
  intro t ht
  have hD := measurable_decoderIn t hr.1
  have hh : Recovers (inOrder t ν) (decoderIn t D) := by
    refine ⟨hD,?_⟩
    intro u m
    rw [inOrder,orderLaw,ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff (orderSample_measurable t).aemeasurable
      (hD (measurableSet_singleton (u,m)))).mpr ((ha u m).mono fun _ h => h t ht)
  exact ⟨hh,hh.singular⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {shift : ℝ → ℝ} {T J : ℕ → ℕ → Fourier → ℝ}

/-- The shift can in particular be θ ↦ θ − Cφ(I). -/
theorem kernel_recovery (hf : ∀ θ, KernelFamily φ W (shift θ) (ν θ))
    (ht : ∀ j k, Measurable (T j k)) (hj : ∀ j k, Measurable (J j k))
    (hb : ∀ j k, Measurable (calibration ν J j k))
    (h : ∀ θ m, ∀ᶠ j in atTop, Estimates ν T J θ m j) :
    KernelRecovers ν (decode ν T J) := by
  apply (sample_recovery ht hj hb h).1.all_orders
  exact fun θ m => ((hf θ).support m).mono fun _ hx => hx.2

end Critical.Single
