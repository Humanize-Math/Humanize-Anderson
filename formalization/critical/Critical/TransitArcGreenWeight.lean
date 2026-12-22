import Critical.TransitArcGreenSpatial
import Critical.TransitArcGreenSupport
import Critical.AnnulusFreeTwinCover

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory Set Filter Even Even.Pieces
open scoped ENNReal ProbabilityTheory Classical
open PAM4D FixedMass Metric Cylindrical.Channel Cylindrical.Local
open scoped FixedMass
local instance arcGreenWeightFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

omit [StandardBorelSpace Ω] in
theorem green_weight {A δ : ℝ} (hm : 4*L ≤ n) (d₀ : ℝ)
    (j : Cell n) (ht : ∀ i, ‖E i‖ ≤ 1) (hw : 0 ≤ R₁)
    (hE : ∀ i a, Supported (E i a) (closedBall (tile x i) ((R₁)/16)))
    (hP : ∀ᵐ z ∂μ, ∀ i a, Supported (P i z a) (closedBall (tile x i) ((R₁)/16)))
    (hκ : 0 < κ) (hn : 1 ≤ N) (hg : 0 < g)
    (hs : decayPrice (div_pos hκ (by norm_num : (0:ℝ)<128)) ≤ N)
    (hB : 0 ≤ B) (hN : B ≤ N/16) (hm₀ : 1 ≤ M) (hq : 24 ≤ κ*M)
    (p : UnitTorus × UnitTorus) (hp : p.1 ∈ closure (ball (tile x j) ((1/(n:ℝ))/2)))
    (hδ₀ : 0 < δ) (hdist : Real.exp (-κ*(dist p.1 p.2/(1/(n:ℝ)))) ≤ δ)
    (hV : ∀ᵐ z ∂μ, z ∉ S → v.Pattern x M g κ B (F z))
    (hS : MeasurableSet S) (hδ : μ.real S ≤ Real.exp (-256*b))
    (hU : 0 ≤ U) (hu : ∀ z, ‖(v.greenForm p).comp (F z)‖ ≤ U)
    (hl : (Fintype.card (aperture n (R₁)):ℝ) ≤ Q) (hQ : 1 ≤ Q)
    (hfee : ∀ I : Finset (Cell n), (I.card:ℝ) ≤ Q → Bill μ (localEnvelope hm Y Z P I d₀) A)
    (X : Ω → Directions l) (hX : Bound μ 256 X a)
    (hF : Measurable fun z => v.greenForm p (F z (X z)))
    (he : X = whirl hm Y Z E P d₀) :
    Bound μ 128 (fun z => v.greenForm p (F z (X z)))
      (2*(g*δ/N^10+g*δ*B)*A + (U*a)*Real.exp (-b)) := by
  let G := fun z => (v.greenForm p).comp (F z)
  have hf : ∀ᵐ z ∂μ, z ∉ S → ∀ i (u : Directions l),
      (∀ a, Supported (u a) (closedBall (tile x i) ((R₁)/16))) →
      |G z (u - beams l (tile x j) ((R₁)/4) u)| ≤ sector x j N (g*δ) κ i * ‖u‖ := by
    filter_upwards [hV] with z hz
    intro hz' i u hu'
    exact View.outside_beam (hz hz') hκ hB hn hN hg hm₀ hq hp hδ₀ hdist hu'
  obtain ⟨V,hv,hv'⟩ := cover_sensor hm d₀ j ht hw hE hP hκ hn (mul_pos hg hδ₀) hs hf hl hQ hfee
  let T := fun z => beams l (tile x j) ((R₁)/4) (X z)
  refine sensor_estimate (F:=G) (P:=T) (mul_pos hg hδ₀) hn hB hS hδ hU hF hu hX hv ?_ ?_
  · unfold T
    rw [he]
    exact hv'
  filter_upwards [hV] with z hz
  intro hz'
  exact (hz hz').outside hκ hB hg p (T z) hdist

end Critical.Tangent.FreeSum
