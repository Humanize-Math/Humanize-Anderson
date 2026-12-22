import Critical.TangentThirdDeviation
import Critical.OriginTouchSample

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3FramesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3FramesTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

theorem radius_guide {δ : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 < δ)
    (hr : 1 ≤ R) (ht : Scale t 101 R) (he : fullPrice A B C δ ≤ t)
    (hg : beamPrice A B C δ ≤ t) :
    Scale t 899 (fullPrice A (B*R) C δ) ∧ Scale t 300 (beamPrice A (B*R) C δ) := by
  have hn := zero_le_one.trans hr
  have h₁ := full_nn ha hb hc hd
  have h₂ : 0 ≤ beamPrice A B C δ := by unfold beamPrice statePrice; positivity
  have h₃ : 0 ≤ beamPrice A (B*R) C δ := by unfold beamPrice statePrice; positivity
  have ht' := ht.sq.mul ht
  rw [← pow_succ] at ht'
  exact ⟨((ht'.times _ h₁ he).widen (by decide : (101:ℤ)+101+101+1 ≤ 899)).shrink
      (full_nn ha (mul_nonneg hb hn) hc hd) (full_growth ha hb hc hd hr),
    ((ht.sq.times _ h₂ hg).widen (by decide : (101:ℤ)+101+1 ≤ 300)).shrink h₃
      (beam_growth ha hb hc hd hr)⟩

theorem ThirdSite.build {c₀ D₀ : ℝ} {a : Contact (Tape j) δ}
    (h : Tuning P S Λ y t w D L κ)
    (hw : Weak y t c) (hm : y.S*|c-1| ≤ (t^(-44:ℤ))^2) (hs : D ≤ R)
    (hf : Scale t (-1600) (Real.exp (-(κ*R)))) (he : 16 ≤ D) (hh : D₀ ≤ D)
    (hb : Frame a w B C c₀) (hA : 0 ≤ A) (hk : κ ≤ c₀/2)
    (hr : Responsive a w A D₀ c₀)
    (hp : Scale t 899 (fullPrice A B C δ)) (hg : Scale t 300 (beamPrice A B C δ))
    (hv : ∀ f g z, exactPair y f g z = exactPair a f g (back (S z)))
    (hl : ∀ z, liftOp a (back (S z)) = liftOp y z) :
    ThirdSite P S Λ y t w D L κ R c := by
  have ht := h.arrange.rate
  have hc : 0 < c₀ := by linarith only [hk,ht]
  have hx : Responsive a w A D c₀ := by
    intro R₀ hR u v x hx
    exact hr ((mul_le_mul_of_nonneg_right hh h.arrange.lower.le).trans hR) hx
  have hq : Local P (back ∘ S) (slab y.field) w (fullPrice A B C δ) D c₀ :=
    hb.localized hA h.span hc.le hx (back_meas.comp h.meas) hv
  have hp' := (hq.pull back_ok).weaken h.arrange.lower h.arrange.distance hp.nn
    le_rfl (show κ ≤ c₀ from by linarith only [hc,hk])
  exact ⟨h,hw,hm,hs,hf,⟨_,hp,hp'⟩,_,_,hg,beam_slow (hb.lift hx hA he hc) hk,hl⟩

end ThirdLocal

end Residual
end Critical.Trajectory.FirstContact.Outer
