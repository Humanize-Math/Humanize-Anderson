import Critical.AnnulusFreePickFields
import Critical.AnnulusFreeFitted

noncomputable section
namespace Critical.Tangent.FreeSum
open Cylindrical.Channel
open MeasureTheory Metric FixedMass PAM4D Filter Topology Set
open scoped ENNReal FixedMass
local instance whirlPacketMarketsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlPacketMarketsVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000

variable {Ω : Type*} {l : ℕ}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n L : ℕ} [NeZero n] {N θ ℓ C R g d₀ m ε : ℝ} {x : UnitTorus}
local notation "S" => UnitTorus × UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "K" => UnitTorusOperator
local notation "π₀" => Measure.prod (σ) (σ)


variable {r : Regions UnitTorus μ} {H₀ s : Set Ω} {v : View n N θ}
    {w W c : ℝ} {F U : Ω → K} {Y : Ω → Directions l}




structure Packet (r : Regions UnitTorus μ) (x : UnitTorus) (w B : ℝ) (n l : ℕ) where
  field : Cell n → Ω → ℝ
  source : Cell n → Ω → (Directions l) →L[ℝ] ℝ
  price : Row r.completed x w B field

def Packet.tests {B : ℝ} (p : Packet r x w B n l) (H₀ s : Set Ω)
    (v : View n N θ) (ℓ c ε : ℝ) (F U : Ω → K) (Y : Ω → Directions l)
    (t : S) : Prop :=
  ∀ i, Bill (μ.restrict s) (fun z =>
      (Measure.real (π₀) (patch (1/(n:ℝ)) ℓ 0)) * v.localValue x (F z) i t - p.field i z) (ε/8) ∧
    Bill (μ.restrict s) (fun z =>
      (Measure.real (π₀) (patch (1/(n:ℝ)) ℓ 0)) * v.localValue x (U z) i t -
        Response.focused μ r H₀ x w c p.source i z (Y z)) (ε/8)

def LocalSamples (r : Regions UnitTorus μ) (x : UnitTorus) (w B : ℝ)
    (H₀ s : Set Ω) (v : View n N θ) (ℓ c ε : ℝ) (F U : Ω → K)
    (Y : Ω → Directions l) : Prop :=
  ∀ t : S, ∃ p : Packet r x w B n l, ∀ᶠ u in 𝓝 t, u ∈ patch (1/(n:ℝ)) ℓ 0 → p.tests H₀ s v ℓ c ε F U Y u

variable {B : ℝ} {D : Cell n → Ω → (Directions l) →L[ℝ] ℝ}

omit [IsProbabilityMeasure μ] in
theorem LocalSamples.install
    (p : LocalSamples r x w B H₀ s v ℓ c ε F U Y)
    (hH : MeasurableSet H₀) (h₁ : ∀ᵐ z ∂μ, z ∈ H₀)
    (hr : ∀ V, r.info V ≤ (inferInstance : MeasurableSpace Ω)) (hw : 0 < w)
    (hF : ∀ i, Measurable (fun z : (S) × Ω => v.localValue x (F z.2) i z.1))
    (hU : ∀ i, Measurable (fun z : (S) × Ω => v.localValue x (U z.2) i z.1))
    (hY : StronglyMeasurable Y)
    (hD : ∀ i, Bill (μ.restrict s) (fun z => v.cellMean ℓ x (U z) i - D i z (Y z)) (ε/8)) :
    ∃ b : (S) → Packet r x w B n l,
      (∀ i, Measurable[(inferInstance : MeasurableSpace (S)).prod
        (r.completed.info (closedBall (tile x i) w))]
        (fun z : (S) × Ω => (b z.1).field i z.2)) ∧
      Response.JointForms r x w (fun t => Response.focused μ r H₀ x w c (b t).source) ∧
      SampleProfile (μ.restrict s) v x ℓ ε F (fun t => (b t).field) ∧
      ApproxSlices (μ.restrict s) v x ℓ ε U
        (fun t i z => Response.focused μ r H₀ x w c (b t).source i z (Y z))
        (fun i z => D i z (Y z)) := by
  obtain ⟨I,tag,E,ht,hb⟩ := finite_selection
    (fun u (b : Packet r x w B n l) => u ∈ patch (1/(n:ℝ)) ℓ 0 → b.tests H₀ s v ℓ c ε F U Y u) p
  let b := fun u => E (tag u)
  have he : Response.JointForms r x w (fun t => Response.focused μ r H₀ x w c (b t).source) :=
    selected_screen ht hH h₁ hr hw (fun i => (E i).source)
  refine ⟨b,?_,he,⟨hF,?_,?_,fun t hu i => (hb t hu i).1⟩,
    ⟨hU,?_,?_,hD,fun t hu i => (hb t hu i).2⟩⟩
  · intro i
    exact (selected_meas (mΩ:=r.completed.info (closedBall (tile x i) w))
      (F:=fun a => (E a).field i) ht fun a =>
        ((E a).price.local_meas i).stronglyMeasurable).measurable
  · intro i
    exact (selected_meas (F:=fun a => (E a).field i) ht fun a =>
        ((E a).price.centered.measured i).stronglyMeasurable).measurable
  · intro i z
    exact selected_integrable ht (fun a => (E a).field i z)
  · intro i
    exact beam_link (he.measured i) (hY.comp_measurable measurable_snd)
  intro i z
  exact selected_integrable ht (fun a => Response.focused μ r H₀ x w c (E a).source i z (Y z))

end Critical.Tangent.FreeSum
