import Critical.AnnulusFreeTwinCircle
import Critical.AnnulusFreeTwinPrice

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory Set Filter Even Even.Pieces
open scoped ENNReal ProbabilityTheory Classical
open PAM4D FixedMass Metric Cylindrical.Channel Cylindrical.Local
open scoped FixedMass
local instance whirlConditionedGeneralFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 770000
set_option synthInstance.maxHeartbeats 100000

variable {Ω : Type} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a b U c B g κ M N θ Q : ℝ} {S : Set Ω}
    {l n L : ℕ} [NeZero n] {r : Regions UnitTorus μ} {H : Set Ω} {x : UnitTorus}
    {G : Ω → (Directions l) →L[ℝ] ℝ} {Y Z : Cell n → Ω → ℝ}
    {F : Ω → (Directions l) →L[ℝ] UnitTorusOperator} {v : View n N θ}
    {E : Cell n → Directions l} {P : Cell n → Ω → Directions l}
local notation "R₁" => 256*(1+|M|)*Real.log N/(n:ℝ)
local notation "δ₀" => g/N^10

omit [StandardBorelSpace Ω] [IsProbabilityMeasure μ] in
theorem cover_sensor {A : ℝ} (hm : 4*L ≤ n) (d₀ : ℝ)
    (j : Cell n) (ht : ∀ i, ‖E i‖ ≤ 1) (hw : 0 ≤ R₁)
    (hE : ∀ i a, Supported (E i a) (closedBall (tile x i) ((R₁)/16)))
    (hP : ∀ᵐ z ∂μ, ∀ i a, Supported (P i z a) (closedBall (tile x i) ((R₁)/16)))
    (hκ : 0 < κ) (hn : 1 ≤ N) (hg : 0 < g)
    (hs : decayPrice (div_pos hκ (by norm_num : (0:ℝ)<128)) ≤ N)
    (hf : ∀ᵐ z ∂μ, z ∉ S → ∀ i (u : Directions l),
      (∀ a, Supported (u a) (closedBall (tile x i) ((R₁)/16))) →
      |G z (u - beams l (tile x j) ((R₁)/4) u)| ≤ sector x j N g κ i * ‖u‖)
    (hl : (Fintype.card (aperture n (R₁)):ℝ) ≤ Q) (hQ : 1 ≤ Q)
    (hfee : ∀ I : Finset (Cell n), (I.card:ℝ) ≤ Q → Bill μ (localEnvelope hm Y Z P I d₀) A) :
    ∃ V : Ω → ℝ, Bill μ V (2*δ₀*A) ∧
      ∀ᵐ z ∂μ, let y := whirl hm Y Z E P d₀ z
               let p := beams l (tile x j) ((R₁)/4) y
               δ₀*‖p‖ ≤ V z ∧ (z ∉ S → |G z (y - p)| + δ₀*‖p‖ ≤ V z) := by
  let w := sector x j N g κ
  have hn' := zero_lt_one.trans_le hn
  have hδ : 0 ≤ δ₀ := by positivity
  have hw' (i : Cell n) : 0 ≤ w i := by unfold w sector; positivity
  have h₁ := weighted_envelope hm Y Z P d₀ w hw'
    (fun i => hfee {i} (by simpa only [Finset.card_singleton,Nat.cast_one] using hQ))
  have h₂ := hfee (circle (R₁) j)
    ((Nat.cast_le.mpr (Finset.card_image_le.trans_eq Finset.card_univ)).trans hl)
  have h₃ := h₂.scale (δ₀)
  rw [abs_of_nonneg hδ] at h₃
  refine ⟨_,(h₁.add h₃).mono ?_,?_⟩
  · have h₄ := mul_le_mul_of_nonneg_right (sector_total hκ hg hn hs x j) h₂.nn
    change (∑ i, w i)*A ≤ _ at h₄
    linarith only [h₄]
  filter_upwards [hP,hf] with z hp hz
  have hv := mul_le_mul_of_nonneg_left (whirl_circle hm Y Z E P d₀ z j hw ht hE hp) hδ
  refine ⟨hv.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw' i) (local_nonneg hm Y Z P d₀ z))),?_⟩
  intro hS
  refine add_le_add ?_ hv
  let D := (G z).comp (ContinuousLinearMap.id ℝ _ - beams l (tile x j) ((R₁)/4))
  have hD (i) (u : Directions l) (hu' : ∀ a, Supported (u a) (closedBall (tile x i) ((R₁)/16))) :
      ‖D u‖ ≤ w i * ‖u‖ := by
    change |G z (u - beams l (tile x j) ((R₁)/4) u)| ≤ _
    exact hz hS i u hu'
  exact weighted_whirl hm Y Z E P d₀ w (A:=D) z
    (fun i => (hD i _ (hE i)).trans (mul_le_of_le_one_right (hw' i) (ht i)))
    (fun i => hD i _ (hp i))

end Critical.Tangent.FreeSum
