import Critical.TransitArcLegRebuild
import Critical.TransitArcLegResample

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegExteriorSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm Shield.Alarm.Mass Shield.Alarm.OffBall Seed ProbabilityTheory
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {F G : (ℕ → Ω) → E₀} {t w A B K D κ R : ℝ} {b : Seed.Cover w}
local notation "ν₀" => Seed.product P

open Tangent.Even Trajectory.FirstContact.Outer.Modulation
local notation "μ₀" => (Seed.product P : Measure (ℕ → Ω))
variable {f : Fin b.n → (ℕ → Ω) → E₀}

open RealAxis
variable {a₀ : HeatSymbol} {a L : Coordinates.Kinetic} {s η σ N Z : ℝ}
  {p : Seed.Cover (Real.sqrt t)} {d : Modes.Sample (ℕ → Ω)} {Q : (ℕ → Ω) → Op}

variable {i j : Fin b.n} {r : ℝ} {hr : 0 < r}


local notation "μ₂" => (Measure.prod μ₀ μ₀)


abbrev localNoise (S : Set UnitTorus) := ℕ × RawTest S → ℝ
abbrev splitNoise (S : Set UnitTorus) := localNoise S × localNoise Sᶜ

def splitSample (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (S : Set UnitTorus) (v : (ℕ → Ω) × (ℕ → Ω)) : splitNoise S :=
  (rawRead W S v.1,rawRead W Sᶜ v.2)

variable {S : Set UnitTorus} {T : splitNoise S → Op}

theorem fresh_parts (ht : StronglyMeasurable T)
    (he : ∀ᵐ z ∂μ₀, T (splitSample W S (z,z)) = Q z)
    (hi : Integrable Q μ₀) (hr : 0 < r) :
    StronglyMeasurable (T ∘ splitSample W S) ∧ Integrable (T ∘ splitSample W S) μ₂ ∧
      StronglyMeasurable[(rawInfo W S).space.prod inferInstance] (T ∘ splitSample W S) ∧
      SameKernel ν₀ hr Q (T ∘ splitSample W S) := by
  have hx := rawRead_measurable W S
  have hy := rawRead_measurable W Sᶜ
  have hd := rawRead_indep W (show Disjoint S Sᶜ from disjoint_compl_right)
  have hl : Measurable[(rawInfo W S).space] (rawRead W S) :=
    Measurable.of_comap_le le_rfl
  refine ⟨split_local hx hy ht,split_integrable hx hy ht hd he hi,?_,
    same_kernel_of_split hr hx hy ht hd he⟩
  exact @split_local _ _ _ _ _ _ _ _ _ (rawInfo W S).space _ hl hy ht

theorem raw_kernel_rows (hm : StronglyMeasurable Q) (hi : Integrable Q μ₀)
    (hp : ∀ i j, KernelMoments ν₀ hr Q (b.center i) (b.center j) w 4
      (rowPrice b i j κ A/blockScale w))
    (hl : ∀ i j, ∀ R : ℝ, D*w ≤ R → dist (b.center i) (b.center j) ≤ R/8 →
      let S := Metric.closedBall (b.center i) (R/4)
      ∃ T : splitNoise S → Op, StronglyMeasurable T ∧
        (∀ᵐ z ∂μ₀, T (splitSample W S (z,z)) = Q z) ∧
        KernelMoments (twoCopies ν₀) hr (fun v => Q v.1 - T (splitSample W S v))
          (b.center i) (b.center j) w 4 (A*localTail κ w R/blockScale w)) :
    KernelRowData W b hr Q A D κ := by
  apply ResampledKernel.rows
  refine ⟨hm,hp,?_⟩
  intro i j R hR hd
  obtain ⟨T,ht,he,hf⟩ := hl i j R hR hd
  obtain ⟨h₁,h₂,h₃,h₄⟩ := fresh_parts ht he hi hr
  exact ⟨_,h₁,h₂,h₃,h₄,hf⟩

end Critical.LinearFlow.Meter
