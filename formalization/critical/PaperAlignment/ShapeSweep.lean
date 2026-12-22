import PaperAlignment.ShapeClusterMatch
import PaperAlignment.ShapePolygon

/-! Compact continuation from one-sided, pointwise shape bounds.
The smoothed test may depend on the anchor, but is kept unchanged
within a full piece, however many substeps are needed. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology Set VaryEndpoint Modes
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000


namespace Sweep

variable {X : Type*} [MetricSpace X]

/-- Compactness turns a sequential local response into a common step
length for all points of a closed portion of the experiment. -/
theorem uniform_step {K : Set X} (hk : IsCompact K) (P : X → ℝ → Prop)
    (h : ∀ x ∈ K, ∀ (z : ℕ → X), (∀ n, z n ∈ K) → Tendsto z atTop (𝓝 x) →
      ∀ s : ℕ → ℝ, (∀ n, 0 < s n) → Tendsto s atTop (𝓝 0) →
        ∀ᶠ n in atTop, P (z n) (s n)) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, ∀ s : ℝ, 0 < s → s ≤ r → P x s := by
  by_contra! hbad
  let r := fun n : ℕ => 1/((n:ℝ)+1)
  have hr (n) : 0 < r n := by unfold r; positivity
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose z hz s hs hs' hf using fun n => hbad (r n) (hr n)
  obtain ⟨x,hx,σ,hσ,hz'⟩ := hk.tendsto_subseq hz
  have hl := squeeze_zero (fun n => (hs n).le) hs' ht
  obtain ⟨n,hn⟩ := (h x hx (z ∘ σ) (fun n => hz (σ n)) hz'
    (s ∘ σ) (fun n => hs (σ n)) (hl.comp hσ.tendsto_atTop)).exists
  exact hf (σ n) hn

/-- The state constraints kept between anchor resets. No continuity of
the auxiliary randomization or its choice of direction is needed. -/
structure Piece (X : Type*) [MetricSpace X] where
  K : Set X
  compact : IsCompact K
  time : X → ℝ
  law : X → Law
  observe : X → (Fourier → ℝ) → ℝ
  travel : X → X → ℝ → Prop
  refl : ∀ x, travel x x 0
  trans : ∀ {x y z a b}, travel x y a → travel y z b → travel x z (a+b)
  e : ℝ
  nonneg : 0 ≤ e
  accurate : ∀ x ∈ K, ∀ f : Fourier → ℝ, Paper.BL.Test f →
    |(∫ t, f t ∂(law x : Measure Fourier)) - observe x f| ≤ e

namespace Piece
variable (p : Piece X)

def test (x y : X) (s : ℝ) : Prop :=
  ∀ f : Fourier → ℝ, Paper.BL.Test f → |p.observe x f - p.observe y f| ≤ p.e*s

theorem test_add {x y z : X} {a b : ℝ} (h : p.test x y a) (g : p.test y z b) :
    p.test x z (a+b) := by
  intro f hf
  rw [mul_add]
  exact (abs_sub_le _ (p.observe y f) _).trans (add_le_add (h f hf) (g f hf))

theorem law_bound {x y : X} {s : ℝ} (hx : x ∈ p.K) (hy : y ∈ p.K)
    (hs : s ≤ 1) (h : p.test x y s) : Paper.BL.ld (p.law x) (p.law y) ≤ 3*p.e := by
  apply (Paper.BL.le_iff _ _).mpr
  intro f hf
  refine (abs_sub_le _ (p.observe x f) _).trans ?_
  refine (add_le_add (p.accurate x hx f hf) (abs_sub_le _ (p.observe y f) _)).trans ?_
  rw [abs_sub_comm (p.observe y f)]
  linarith only [h f hf,p.accurate y hy f hf,mul_le_mul_of_nonneg_left hs p.nonneg]

def region (x : X) (b : ℝ) : Set X :=
  {z | z ∈ p.K ∧ p.time x ≤ p.time z ∧ p.time z ≤ b ∧
    p.travel x z (p.time z - p.time x) ∧ Paper.BL.ld (p.law x) (p.law z) ≤ 3*p.e}

def response (z : X) (s : ℝ) : Prop :=
  ∃ y ∈ p.K, p.time y = p.time z + s ∧ p.travel z y s ∧ p.test z y s

def localResponse (x : X) (b : ℝ) : Prop :=
  ∀ w ∈ p.region x b, ∀ (z : ℕ → X), (∀ n, z n ∈ p.region x b) → Tendsto z atTop (𝓝 w) →
    ∀ s : ℕ → ℝ, (∀ n, 0 < s n) → Tendsto s atTop (𝓝 0) →
      ∀ᶠ n in atTop, p.time (z n) + s n ≤ b → p.response (z n) (s n)

end Piece
end Sweep
end Critical.Shape
