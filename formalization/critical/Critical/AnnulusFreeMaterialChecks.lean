import Critical.AnnulusFreePacket

noncomputable section
namespace Critical.Tangent.FreeSum
open Cylindrical.Channel
open MeasureTheory Metric FixedMass PAM4D Filter Topology Set
open scoped ENNReal FixedMass
local instance whirlPacketBaseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlPacketBaseVolume :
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





variable {cap : ℝ}


structure CheckReadings (r : Regions UnitTorus μ) (H₀ : Set Ω) (x : UnitTorus)
    (ℓ C R g ε cap H : ℝ) (v : View n N θ)
    (V : Cell n → Ω → ℝ) (P : Cell n → Ω → Directions l)
    (b : Cell n → Directions l) (source : Cell n → Ω → (Directions l) →L[ℝ] ℝ)
    (F : Ω → K) (D : Ω → (Directions l) →L[ℝ] K) (s : Set Ω)
    (G T : Ω → K) (Y : Ω → Directions l) : Prop where
  constant : Rectangle μ x (fun i j z =>
    Response.focused μ r H₀ x (C*Real.log N/n) (cap/8*g) source j z (b i) -
      v.raw x (D z (b i)) j) (g/N^6)
  paired : Rectangle μ x (fun i j z =>
    Response.focused μ r H₀ x (C*Real.log N/n) (cap/8*g) source j z (P i z) -
      v.raw x (D z (P i z)) j) ((g*H/N^6)/4)
  patches : PairTest r x (fun i z => V i z - v.raw x (T z) i)
    (fun j z => v.raw x (G z) j) ((g*H/N^6)/4)
  measured : ∀ i, Measurable (fun z : (S) × Ω => v.localValue x (F z.2) i z.1)
  measuredRate : ∀ i, Measurable
    (fun z : (S) × Ω => v.localValue x (D z.2 (Y z.2)) i z.1)
  localized : LocalSamples r x (C*Real.log N/n) (allowance N θ*R/8) H₀ s v ℓ (cap/8*g) ε
    F (fun z => D z (Y z)) Y
  accrued : ∀ i, Bill (μ.restrict s) (fun z =>
    v.cellMean ℓ x (D z (Y z)) i - Response.focused μ r H₀ x (C*Real.log N/n) (cap/8*g) source i z (Y z)) (ε/8)
  remote : v.Exterior (μ.restrict s) (fun z => F z + D z (Y z)) ℓ ε

variable {hm : 4*L ≤ n} {Z : Cell n → Ω → ℝ} {b : Response μ n (Directions l)}
    {H : ℝ} {D : Ω → (Directions l) →L[ℝ] K}
    {G T : Ω → K} {source : Cell n → Ω → (Directions l) →L[ℝ] ℝ}

omit [IsProbabilityMeasure μ] in
theorem CheckReadings.fitted (h :
    CheckReadings r H₀ x ℓ C R g ε cap H v b.Y b.primitive b.basis source F D s G T Y)
    (hd : b.D = Response.focused μ r H₀ x (C*Real.log N/n) (cap/8*g) source)
    (hy : Y = whirl hm b.Y Z b.basis b.primitive d₀)
    (hH : MeasurableSet H₀) (h₁ : ∀ᵐ z ∂μ, z ∈ H₀)
    (hr : ∀ V, r.info V ≤ (inferInstance : MeasurableSpace Ω))
    (hℓ : 0 < ℓ) (hw : ℓ+1 ≤ C*Real.log N) (hmY : StronglyMeasurable Y) :
    ∃ f : Fitted r H₀ x C R g d₀ ε cap H hm v Z b F D s G T, f.ℓ = ℓ := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have he : 0 < (C*Real.log N/n) := div_pos (by linarith only [hw,hℓ]) hn
  obtain ⟨E,hE,hD,hf,hu⟩ := h.localized.install hH h₁ hr he h.measured h.measuredRate hmY
    (D:=Response.focused μ r H₀ x (C*Real.log N/n) (cap/8*g) source) h.accrued
  refine ⟨⟨source,hd,ℓ,hw,patch_positive (by positivity) hℓ,
    fun t => (E t).field,fun t => (E t).source,fun t => (E t).price,hE,hD,
    ?_,?_,h.patches,hf,?_,?_⟩,rfl⟩
  · rw [hd]; exact h.constant
  · rw [hd]; exact h.paired
  · rw [← hy,hd]; exact hu
  rw [← hy]; exact h.remote

end Critical.Tangent.FreeSum
