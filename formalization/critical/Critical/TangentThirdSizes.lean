import Critical.TangentThirdTree
import Critical.TangentThirdDeviation

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3SizesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3SizesTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}


open Modulation ProbabilityTheory
namespace Residual
open Tangent.Cubic (avg)
local notation "τ₃" => Tangent.Cubic.triple
variable {Z F G J : Ω → ℂ} {L E t w : ℝ}

open Shield.Alarm Shield.Alarm.Mass
open Shield.Method.Vary.Gauge.Shot (Scale)
open Tangent.Origin (root hundred grows)
open scoped ENNReal
variable {x x' : UnitTorus} {R κ τ ε g : ℝ} {Λ : Ω → ℝ}

namespace ThirdLocal
variable {q d s b : ℝ} {a r ξ η l k : Op} {u v : H}

open Shield.Method.Vary.Gauge.Shot (liftOp)
open Born
variable {δ γ c : ℝ} (y : Contact Ω δ)
  (φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
local notation "bare₀" => fun z => ((y.S:ℂ) • y.bare z : Op)
local notation "ξ₀" => source φ W i y.S γ
local notation "η₀" => source ψ W i y.S γ
local notation "K₀" => y.a.shortGreen y.s
local notation "F₀" => freeNoise φ W i γ
local notation "T₀" => freeNoise ψ W i γ

open Touch Shield.Method Shield.Method.Paths Start
variable {j : ℕ} {S : Ω → Tape (j+1)} {π π' : Tape (j+1) → Tape j}
  {p : Seed.Cover w} {y φ ψ W i} {U V Q : Ω → Op}

theorem warmup (φ ψ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hD : 16 ≤ D) (hk : 0 < κ) (hC : 0 ≤ C) :
    ∀ᶠ t : ℝ in atTop, ∀ {i : Cutoff} {γ w R : ℝ} {a : Contact Ω δ}
      {j : ℕ} (T : Ω → Tape (j+1)),
    1 ≤ i.length → 16416 ≤ Real.exp i.length →
    i.ε * (2*(φ.radius+3)) < 1 → i.ε * (2*(ψ.radius+3)) < 1 →
    0 < γ → γ*Real.sqrt i.length ≤ 16 →
    0 < w → w ≤ 1 → a.S=w^2 → Scale t 3 (w^2/i.ε^2) →
    Scale t (-49) γ → Scale t 101 R →
    Measurable T → ThreeTape P T (D*w) →
    (∀ z, back (T z) 0 = φ.sample W i.ε z) → (∀ z, front (T z) 0 = ψ.sample W i.ε z) →
    ‖normalized a‖ ≤ 1 → Rapid (a.a.shortGreen a.s) w C κ →
    ∃ Λ : Ω → ℝ, Tuning P T Λ a t w D (readRadius t) κ ∧
      Ordinary φ W i T Λ back a.S γ w t R ∧ Ordinary ψ W i T Λ front a.S γ w t R := by
  have ht : Tendsto (fun t : ℝ => t^(4:ℤ)) atTop atTop := by
    simpa only [show (4:ℤ)=↑(4:ℕ) by decide, zpow_natCast] using (tendsto_pow_atTop (α:=ℝ) (by decide : (4:ℕ) ≠ 0))
  filter_upwards [eventually_ge_atTop (256:ℝ),eventually_ge_atTop C,
    ht.eventually (Touch.envelope φ W ψ),moderate φ W 8200,moderate ψ W 8200,radius_small hk D]
    with t ht hc he hu hv hq
  intro i γ w R a j T hi hi' hφ hψ hg hg' hw hw' hw₀ hs hγ hr hm h₀ h₁ h₂ h₃ h₄
  obtain ⟨Λ,hl,hf,hg₀⟩ := he hi hi' hφ hψ a.positive hg hg'
    (by rw [hw₀];exact (hs.widen (by decide : (3:ℤ) ≤ 4)).le)
  exact ⟨Λ,⟨⟨hs.big,hw,hw',hk,by linarith only [hD],hq.1,hq.2,h₀,hl⟩,hm,hw₀,ht,
    by linarith only [hD],h₃,_,Scale.fixed hs.big hC hc,h₄⟩,
    ⟨⟨back_ok,h₁,hf⟩,by rw [hw₀];exact hu hφ hw hg hs hγ hr⟩,
    ⟨⟨front_ok,h₂,hg₀⟩,by rw [hw₀];exact hv hψ hw hg hs hγ hr⟩⟩

end ThirdLocal

end Residual
end Critical.Trajectory.FirstContact.Outer
