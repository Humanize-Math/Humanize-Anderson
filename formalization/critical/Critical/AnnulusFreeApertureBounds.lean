import Critical.AnnulusFreeApertureWall
import Critical.AnnulusFreeApertureRaw
import Critical.AnnulusFreeRectangle

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Set Filter Topology Metric PAM4D FixedMass
open Cylindrical Cylindrical.Channel Cylindrical.Local
open scoped FixedMass InnerProductSpace Classical
local instance whirlApertureBoundsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {l n : ℕ} {r : Regions UnitTorus μ} {H : Set Ω}
    {x : UnitTorus} {R c M B κ L D : ℝ} {Y : Cell n → Ω → Directions l}
    {F G : Cell n → Ω → (Directions l) →L[ℝ] ℝ}

structure ApertureBounds (μ : Measure Ω) (x : UnitTorus) (R c M κ L D : ℝ)
    (F G : Cell n → Ω → (Directions l) →L[ℝ] ℝ) : Prop where
  positive : 0 < c
  nonnegative : 0 ≤ M
  decay : 0 < κ
  small : 0 ≤ L
  maximum : ∀ i, ∀ᵐ z ∂μ, ‖F i z‖ ≤ M
  exception : ∀ i, ∃ E : Set Ω, MeasurableSet E ∧
    (∀ᵐ z ∂μ, z ∉ E → ‖F i z‖ ≤ c/2) ∧ μ.real E ≤ D
  cut : ∀ i j, dist (tile x i) (tile x j) ≤ R/8 →
    Even.Bound μ 2 (fun z => (F j z - G j z).comp (beams l (tile x i) (R/16)))
      (L * Real.exp (-κ * separation x i j) + Real.sqrt (D*M/(c/2))*M)
  cross : ∀ i j, R/8 < dist (tile x i) (tile x j) →
    Even.Bound μ 2 (fun z => (F j z).comp
      (crossBeams l (tile x j) (tile x i) (R/4) (R/16)))
      (L * Real.exp (-κ * separation x i j) + Real.sqrt (D*M/(c/2))*M)
  outer : ∀ i j, R/8 < dist (tile x i) (tile x j) →
    Even.Bound μ 2 (fun z => (G j z).comp (beams l (tile x i) (R/16)))
      (L * Real.exp (-κ * separation x i j) + Real.sqrt (D*M/(c/2))*M)

variable [StandardBorelSpace Ω]

theorem ApertureBounds.price (h : ApertureBounds μ x R c M κ L D F G)
    (hu : ∀ V, r.info V ≤ m₀)
    (hi : ∀ i, Integrable (F i) μ) (hH : ∀ᵐ z ∂μ, z ∈ H) (hH' : MeasurableSet H)
    (hy : ∀ i, Even.Bound μ 128 (Y i) B)
    (hm : ∀ i, StronglyMeasurable[r.completed.info (closedBall (tile x i) (R/16))] (Y i))
    (hs : ∀ i, ∀ᵐ z ∂μ, ∀ a, Supported (Y i z a) (closedBall (tile x i) (R/16)))
    (i j : Cell n) :
    let V := fun z => apertureField μ r H (tile x j) (R/4) c (F j) z (Y i z) - G j z (Y i z)
    Integrable V μ ∧ |∫ z, V z ∂μ| ≤ (2*L*B) * Real.exp (-κ * separation x i j)
      + 3*(Real.sqrt (D*M/(c/2))*(M*B)) := by
  intro V
  have hh := h.nonnegative
  have hb := (hy i).pos
  have hl := h.small
  rcases le_or_gt (dist (tile x i) (tile x j)) (R/8) with hd|hd
  · have hsub : closedBall (tile x i) (R/16) ⊆ closedBall (tile x j) (R/4) := by
      intro z hz
      exact mem_closedBall.mpr ((dist_triangle z (tile x i) (tile x j)).trans
        (by linarith only [mem_closedBall.mp hz,hd,dist_nonneg (x:=tile x i) (y:=tile x j)]))
    obtain ⟨E,he,hg,hd'⟩ := h.exception j
    have hc := h.positive
    obtain ⟨hv,hp⟩ := aperture_near_cost (r:=r) (G:=G j) (hu _) (hi j)
      (h.maximum j) hh hc hH hH' (hy i)
      ((hm i).mono (r.completed.mono hsub)) hsub (hs i) he hg (h.cut i j hd)
    have ht := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd' hh) (by positivity : 0 ≤ c/2))) (by positivity : 0 ≤ M*B)
    refine ⟨hv,hp.trans ?_⟩
    linarith only [ht,show 0 ≤ L * Real.exp (-κ * separation x i j) * B by positivity,
      show 0 ≤ Real.sqrt (D*M/(c/2))*(M*B) by positivity]
  have he := aperture_cross (r:=r) (x:=tile x j) (R:=R/4) (hu _) (hi j) h.positive.le
    hH' (hy i) (hs i) (h.cross i j hd)
  have hf := supported_cost (F:=G j) (hy i) (hs i) (h.outer i j hd)
  refine ⟨he.1.sub hf.1,?_⟩
  unfold V
  rw [integral_sub he.1 hf.1]
  refine (abs_sub _ _).trans ((add_le_add he.2 hf.2).trans ?_)
  linarith only [show 0 ≤ Real.sqrt (D*M/(c/2))*(M*B) by positivity]

theorem ApertureBounds.rectangle (h : ApertureBounds μ x R c M κ L D F G)
    (hu : ∀ V, r.info V ≤ m₀)
    (hi : ∀ i, Integrable (F i) μ) (hH : ∀ᵐ z ∂μ, z ∈ H) (hH' : MeasurableSet H)
    (hy : ∀ i, Even.Bound μ 128 (Y i) B)
    (hm : ∀ i, StronglyMeasurable[r.completed.info (closedBall (tile x i) (R/16))] (Y i))
    (hs : ∀ i, ∀ᵐ z ∂μ, ∀ a, Supported (Y i z a) (closedBall (tile x i) (R/16)))
    {ε : ℝ} (hb : 0 ≤ B)
    (he : (2*L*B) * decayPrice h.decay + (n:ℝ)^4 * (3*(Real.sqrt (D*M/(c/2))*(M*B))) ≤ ε) :
    Rectangle μ x (fun i j z =>
      apertureField μ r H (tile x j) (R/4) c (F j) z (Y i z) - G j z (Y i z)) ε := by
  have hp := h.price hu hi hH hH' hy hm hs
  have hl := h.small
  exact ⟨fun i j => (hp i j).1,κ,h.decay,2*L*B,_,by positivity,he,fun i j => (hp i j).2⟩

end Critical.Tangent.FreeSum
