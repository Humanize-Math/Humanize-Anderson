import Critical.OriginVelocityRare
import Critical.ResidualApart

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovVarianceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovVarianceTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}

variable {y}



variable {Λ : Type} [MeasurableSpace Λ] {b₀ : Contact Λ δ} {u : Ω → Λ}

def entry (b₀ : Contact Λ δ) (u : Ω → Λ) (T : Ω → Op) (f g : H) (z : Ω) :=
  variation b₀ (T z) (u z) f g

structure Thin (P : ProbabilityMeasure Ω) (b₀ : Contact Λ δ) (u : Ω → Λ)
    (T : Ω → Op) (w B C κ J L D : ℝ) : Prop where
  frame : Frame b₀ w B C κ
  upper : w ≤ 1
  radius : 8 ≤ L
  cost : 0 ≤ J
  ext : 0 ≤ D
  meas : ∀ f g, Measurable (entry b₀ u T f g)
  bound : ∀ᵐ z ∂(P : Measure Ω), w^2*‖T z‖ ≤ J
  travel : ∀ᵐ z ∂(P : Measure Ω), Travels (T z) w
  rare : ∀ x : UnitTorus, ∃ S : Set Ω, MeasurableSet S ∧ (P : Measure Ω).real S ≤ D^2 ∧
    ∀ᵐ z ∂(P : Measure Ω), z ∉ S → ∀ f, Inside f x (L*w/4) → T z f = 0

variable (h : Thin P b₀ u T w B C κ J L D)
include h

theorem Thin.size (hf : Probe w x f) (hg : Probe w x' g) :
    ∀ᵐ z ∂μ, ‖entry b₀ u T f g z‖ ≤ w^2*magnitude J B δ := by
  filter_upwards [h.bound] with z hz
  exact h.frame.variation_size (u z) hz hf hg

theorem Thin.moment (hf : Probe w x f) (hg : Probe w x' g) :
    RMS P (entry b₀ u T f g) (w^2*priceRare J B C δ κ L D) := by
  obtain ⟨S,hS,hp,he⟩ := h.rare x'
  refine h.frame.local_rare (h.meas _ _) h.cost hS h.ext hp ?_ ?_
  · filter_upwards [h.size hf hg] with z hz
    linarith only [hz,norm_nonneg (entry b₀ u T f g z)]
  filter_upwards [h.bound,he] with z hz h₀ h₁
  have hw := h.frame.lower
  have hr := mul_le_mul_of_nonneg_right h.radius hw.le
  have h₂ := h.frame.variation_error (u z) (u z) hz hf hg hr (fun _ _=>rfl) (fun _ _=>rfl)
  rw [stencil,h₀ h₁ _ (localState_inside _ hg hr hw),inner_zero_right,sub_zero] at h₂
  exact h₂

theorem Thin.far (he : 0 ≤ E) (hf : Probe w x f) (hg : Probe w x' g) (hx : L*w ≤ dist x x') :
    RMS P (entry b₀ u T f g) (w^2*priceRare J B C δ κ L E) := by
  have hw := h.frame.lower
  have hr := mul_le_mul_of_nonneg_right h.radius hw.le
  refine h.frame.local_rare (h.meas _ _) h.cost MeasurableSet.empty he
    (by simpa using sq_nonneg E) ?_ ?_
  · filter_upwards [h.size hf hg] with z hz
    linarith only [hz,norm_nonneg (entry b₀ u T f g z)]
  filter_upwards [h.bound,h.travel] with z hz ht _
  exact h.frame.variation_far (u z) hz hf hg hr ht hx

def variancePrice (w B C δ κ J L D E : ℝ) :=
  12*(priceRare J B C δ κ L D)^2*(row (32*L) 1)^3 +
    12*priceRare J B C δ κ L D*priceRare J B C δ κ L E*(w^12)⁻¹

theorem Thin.variance (he : 0 ≤ E)
    (hl : ∀ {i₁ i₂ i₃ i₄ : UnitTorus} {f₁ f₂ f₃ f₄ : H},
      Probe w i₁ f₁ → Probe w i₂ f₂ → Probe w i₃ f₃ → Probe w i₄ f₄ →
      dist i₁ i₂ ≤ L*w → dist i₃ i₄ ≤ L*w → 32*(L*w) ≤ dist i₁ i₃ →
      ∃ U V : Ω → ℂ, IndepFun U V (P : Measure Ω) ∧
      RMS P (fun z => entry b₀ u T f₁ f₂ z-U z) (w^2*priceRare J B C δ κ L E) ∧
      RMS P (fun z => entry b₀ u T f₃ f₄ z-V z) (w^2*priceRare J B C δ κ L E)) :
    (∫ z, ‖centeredRead P (entry b₀ u T unitVector unitVector) z‖^2 ∂μ) ≤
      variancePrice w B C δ κ J L D E := by
  have hw := h.frame.lower
  obtain ⟨p⟩ := Seed.cover hw
  let Z₀ (i j : Fin p.n) := entry b₀ u T (slice p i unitVector) (slice p j unitVector)
  have hc := site_probe hw p
  have hh : AtRange P p Z₀ (priceRare J B C δ κ L D) (priceRare J B C δ κ L E) L :=
    ⟨hw,h.upper, priceRare_nn h.frame h.cost h.ext,priceRare_nn h.frame h.cost he,
      lt_of_lt_of_le (by norm_num) h.radius,
      fun i j => h.moment (hc i) (hc j),fun i j => h.far he (hc i) (hc j),
      fun i j k l => hl (hc i) (hc j) (hc k) (hc l)⟩
  apply hh.total
  intro z
  let Y : Op := 1-b₀.G (u z)*b₀.b.V (u z)
  have heq (f g : H) : entry b₀ u T f g z = ⟪Y f,T z (Y g)⟫_ℂ := rfl
  unfold Z₀
  simp_rw [heq, ← inner_sum,← map_sum,slice_sum,← sum_inner,← map_sum,slice_sum]

end Residual
end Critical.Trajectory.FirstContact.Outer

