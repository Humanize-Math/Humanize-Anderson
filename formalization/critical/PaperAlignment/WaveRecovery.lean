import PaperAlignment.WaveTheta
import PaperAlignment.SingleKernel

/-! The decoder is a fixed Borel function on the ambient kernel space.
For identification of the coupling alone, no hypothesis about masses
or changes of mollifier enters. -/
noncomputable section
namespace Critical.Waves
open PAM4D FixedMass MeasureTheory Readout Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000

attribute [local instance] Critical.fourier_separable

def thetaReading : Fourier → ℝ := Single.theta theta

theorem measurable_theta : Measurable thetaReading :=
  Single.measurable_readLimit (fun j => Single.measurable_readLimit
    (fun k => (theta_continuous j k).measurable))

def Accurate (μ : Law) (a : ℝ) : Prop :=
  ∀ᶠ j in atTop, Single.ThetaRate μ (theta j) a

theorem read_theta {μ : Law} {a : ℝ} (h : Accurate μ a) :
    ∀ᵐ x ∂(μ : Measure Fourier), thetaReading x = a := by
  obtain ⟨j₀,h₀⟩ := eventually_atTop.1 h
  have hh (j : ℕ) : ∀ᵐ x ∂(μ : Measure Fourier), j₀ ≤ j →
      Single.readLimit (theta j) x = a := by
    by_cases hj : j₀ ≤ j
    · filter_upwards [Single.ae_of_summable_clipped
        (fun k => (theta_continuous j k).measurable) (h₀ j hj).summable] with x hx
      exact fun _ => Single.readLimit_eq hx
    · exact .of_forall fun _ h' => (hj h').elim
  filter_upwards [ae_all_iff.2 hh] with x hx
  apply Single.readLimit_eq
  exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨j₀,fun j hj => (hx j hj).symm⟩)

theorem coupling_unique {μ ρ : Law} {a b : ℝ} (ha : Accurate μ a) (hb : Accurate ρ b)
    (he : μ = ρ) : a = b := by
  subst ρ
  obtain ⟨_,hx,hy⟩ := ((read_theta ha).and (read_theta hb)).exists
  exact hx.symm.trans hy

theorem coupling_singular {μ ρ : Law} {a b : ℝ} (ha : Accurate μ a)
    (hb : Accurate ρ b) (h : a ≠ b) : (μ : Measure Fourier) ⟂ₘ (ρ : Measure Fourier) := by
  refine ⟨thetaReading ⁻¹' {b},measurable_theta (measurableSet_singleton _),?_,?_⟩
  · have hn : ∀ᵐ x ∂(μ : Measure Fourier), thetaReading x ≠ b :=
      (read_theta ha).mono fun _ hx => hx.symm ▸ h
    simpa only [ae_iff, not_not, Set.preimage, Set.mem_singleton_iff] using hn
  · exact ae_iff.mp (read_theta hb)

theorem equal_iff {ν : ℝ → ℝ → Law} {D : Fourier → ℝ × ℝ} (h : Single.Recovers ν D)
    (a m b n : ℝ) : ν a m = ν b n ↔ a = b ∧ m = n := by
  constructor
  · intro he
    have hu := h.2 a m
    rw [he] at hu
    obtain ⟨_,hx,hy⟩ := (hu.and (h.2 b n)).exists
    exact Prod.mk.inj (hx.symm.trans hy)
  · rintro ⟨rfl,rfl⟩
    rfl

end Critical.Waves
