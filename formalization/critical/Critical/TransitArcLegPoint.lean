import Critical.TransitArcLegSite

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegPointSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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

def blockScale (w : ℝ) := 16*w^2*(4*w)^4

def blockSample (b : Seed.Cover w) (i j : Fin b.n) (hr : 0 < r) (M : Op) :=
  slice b i (padded hr M (slice b j unitVector))

theorem sample_diff (b : Seed.Cover w) (i j : Fin b.n) (hr : 0 < r) (M N : Op) :
    blockSample b i j hr (M-N) = blockSample b i j hr M - blockSample b i j hr N := by
  simp only [blockSample,padded,mul_sub,sub_mul,ContinuousLinearMap.sub_apply,slice_sub]

theorem sample_bound (h : KernelMoments ν₀ hr Q (b.center i) (b.center j) w 4 (A/blockScale w))
    (hw : 0 < w) (ha : 0 ≤ A) (hf : Measurable F)
    (he : ∀ᵐ z ∂μ₀, F z = blockSample b i j hr (Q z)) :
    Bound μ₀ 4 F A := by
  have hc : 0 < blockScale w := by unfold blockScale; positivity
  refine (h.slice_bound hw (div_nonneg ha hc.le) hf he).mono ?_
  rw [← mul_assoc]
  exact (mul_div_cancel₀ _ hc.ne').le

def localTail (κ w R : ℝ) := Real.exp (-κ*(R/w))+w^8

structure KernelRowData (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (b : Seed.Cover w) (hr : 0 < r) (Q : (ℕ → Ω) → Op) (A D κ : ℝ) : Prop where
  read : ∀ i j, Measurable (fun z => blockSample b i j hr (Q z))
  price : ∀ i j, KernelMoments ν₀ hr Q (b.center i) (b.center j) w 4
    (rowPrice b i j κ A/blockScale w)
  near : ∀ i j, ∀ R : ℝ, D*w ≤ R → dist (b.center i) (b.center j) ≤ R/8 →
    ∃ U : (ℕ → Ω) → Op,
      Measurable[(rawInfo W (Metric.closedBall (b.center i) (R/4))).space]
        (fun z => blockSample b i j hr (U z)) ∧
      KernelMoments ν₀ hr U (b.center i) (b.center j) w 4
        (rowPrice b i j κ A/blockScale w) ∧
      KernelMoments ν₀ hr (Q-U) (b.center i) (b.center j) w 4
        (A*localTail κ w R/blockScale w)

theorem KernelRowData.rows (h : KernelRowData W b hr Q A D κ)
    (hw : 0 < w) (ha : 0 ≤ A) :
    VectorRows W b (fun z => padded hr (Q z)) A D κ := by
  intro i j
  have hp : 0 ≤ rowPrice b i j κ A := mul_nonneg ha (Real.exp_pos _).le
  refine ⟨h.read i j,sample_bound (h.price i j) hw hp (h.read i j) (.of_forall fun _ => rfl),?_⟩
  intro R hR hd
  obtain ⟨U,hm,hq,he⟩ := h.near i j R hR hd
  have hm' := hm.mono (rawInfo W _).le le_rfl
  refine ⟨_,hm,sample_bound hq hw hp hm' (.of_forall fun _ => rfl),?_⟩
  refine sample_bound he hw (by positivity) ((h.read i j).sub hm') ?_
  filter_upwards with z
  exact (sample_diff b i j hr (Q z) (U z)).symm

end Critical.LinearFlow.Meter
