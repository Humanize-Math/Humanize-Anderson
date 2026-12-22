import Critical.OriginTouchSums

import Critical.OriginTouchLocality

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchBoardFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchBoardTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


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



variable {S₁ S₂ : Tape j → Op}


open Shield.Method.Vary.Gauge.Shot

namespace Touch
open scoped ENNReal
variable (ψ : UnitTorusMollifier) {l s K : ℝ} {Λ : Ω → ℝ} 

variable {Z₁ : H → H → Ω → ℂ}

structure Fee (P : ProbabilityMeasure Ω) (w B : ℝ) (X : Ω → ℂ) : Prop where
  plain : RMS P X (B/w^2)
  centered : RMS P (centeredRead P X) B

theorem board (h : Local P T₀ Z₁ w E D κ) (hw : 0 < w)
    (hu : w ≤ 1) (hd : 0 < D) (he : 0 ≤ E) (hk : 0 < κ)
    (ha : 0 ≤ A) (hs : SeparateTape P T₀ (D*w))
    (hr : ∀ {x x' f g}, Probe w x f → Probe w x' g → RMS P (Z₁ f g) (w^2*A))
    (hx : ∀ (b : Seed.Cover w) z, Z₁ unitVector unitVector z =
      ∑ i, ∑ j, Z₁ (slice b i unitVector) (slice b j unitVector) z)
    (hl : 32*D ≤ L) (hp : E*Real.exp (-(κ/64)*L) ≤ A)
    (hm : 0 ≤ M₀) (hc : 12*A^2*(row L κ)^3 ≤ M₀^2) :
    Fee P w M₀ (Z₁ unitVector unitVector) := by
  obtain ⟨b⟩ := Seed.cover hw
  let Z₂ (i j : Fin b.n) := Z₁ (slice b i unitVector) (slice b j unitVector)
  have hh : Separated P b Z₂ A E D κ := by
    refine ⟨hw,hu,ha,he,hk,hd,fun i j => hr (site_probe hw b i) (site_probe hw b j),
      fun l k _ ru q => h.far (site_probe hw b l) (site_probe hw b k) ru q,?_⟩
    intro l k a e R r' hv hv' hR
    obtain ⟨F,hF,hf⟩ := h.short (site_probe hw b l) (site_probe hw b k) r' hv
    obtain ⟨G,hG,hg⟩ := h.short (site_probe hw b a) (site_probe hw b e) r' hv'
    exact ⟨_,_,hs ((mul_pos hd hw).trans_le r') r' hR hF hG,hf,hg⟩
  exact let ⟨hp',hc'⟩ := summed hh hl hp (hx b) hm hc; ⟨hp',hc'⟩

theorem cell_sum (γ c : ℝ) (b : Seed.Cover w) z :
    pricePair φ W i y ψ γ c unitVector unitVector z =
      ∑ i₁, ∑ j, pricePair φ W i y ψ γ c
        (slice b i₁ unitVector) (slice b j unitVector) z := by
  simp only [pricePair,core,target,leading,lifted_eq,state,wave,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← inner_sum,← sum_inner,
    ← map_sum,slice_sum]

theorem pair_one {F₀ : ℝ} (hd : 0 < δ) (hv : 0 ≤ V) (hf : 0 ≤ F₀) :
    1 ≤ pairCost δ V F₀ J := by
  unfold pairCost partialCost restCost gapPrice jointPrice unpaid
  apply le_add_of_nonneg_left
  positivity
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

