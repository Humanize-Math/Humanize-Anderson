import Critical.TangentThirdInterpolation

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3BoundaryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3BoundaryTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

theorem angle_meas (y : Contact Ω δ) (J : Op) (f g : H) :
    Measurable (slab (angle y J) f g) := by
  rw [funext (angle_apply (y:=y) J f g)]
  have he (z : Ω) : liftOp y z f = y.a.shortGreen y.s (y.field z f) := Slope.lift_action y z f
  simp_rw [he]
  exact (continuous_fst.inner (𝕜 := ℂ) continuous_snd).measurable.comp
    (((y.a.shortGreen y.s).continuous.measurable.comp (y.field_meas f)).prodMk
      (J.continuous.measurable.comp (y.field_meas g)))

theorem Stencil.localized {J : Op} {T : Ω → Tape j} {M₀ : Tape j → Op}
    (h : Stencil y J w C) (ht : y.S=w^2) (hk : 0 < κ)
    (hV : ∀ z, ∀ {x f}, Probe w x f → ‖y.field z f‖ ≤ A)
    (hm : Measurable T) (hb : Beam M₀ w B D κ)
    (he : ∀ z, M₀ (T z) = liftOp y z) :
    Local P T (slab (angle y J)) w (maskPrice A B C) D (κ/2) := by
  have hw := hb.lower
  have hc : 0 ≤ maskPrice A B C := maskPrice_nn hb.cost h.cost
  have hd : 8*w ≤ D*w := mul_le_mul_of_nonneg_right hb.radius hw.le
  constructor
  · intro x x' f g R hf hg hr hx
    refine RMS.of_bound (angle_meas y J f g) (by unfold toll;positivity) fun z => ?_
    obtain ⟨Q,hq,h₀⟩ := h.interpolation (B:=B) hw ht hk
      (by linarith only [hd,hw,hr] : 0 < R) hV
    obtain ⟨c,hi,-,hu⟩ := hb.cut hf (T z) hr
    obtain ⟨d,hj,hs,hv⟩ := hb.cut hg (T z) hr
    have hh := hb.size hf (T z)
    rw [he] at hu hv hh
    have hm := h₀ z hf hg hh c d hs hu hv
    rwa [hi.disjoint (hq hj) (by linarith only [hx,hr,hd,hw]),mul_zero,sub_zero] at hm
  intro x x' f g R hf hg hr hx
  have hr₀ : 0 < R := by linarith only [hr,hw,hd]
  obtain ⟨Q,hq,h₀⟩ := h.interpolation (B:=B) hw ht hk hr₀ hV
  let F (z : Tape j) := ((w^2:ℝ):ℂ)⁻¹*⟪M₀ z f,Q (M₀ z g)⟫_ℂ
  have hF : Measurable F :=
    ((continuous_fst.inner (𝕜 := ℂ) continuous_snd).measurable.comp
      ((hb.measurable f).prodMk (Q.continuous.measurable.comp (hb.measurable g)))).const_mul _
  have hn : Measurable (patched T x R F) := hF.comp ((measurable_splice _ _ _).comp hm)
  refine ⟨F,hF,RMS.of_bound ((angle_meas y J f g).sub hn) (by unfold toll;positivity) ?_⟩
  intro z
  have hj : matchOn j (T z) (splice x (12*R) R (T z)) x (12*R) := splice_inner hr₀ (T z)
  have hh := hb.size hf (T z)
  have hu := hb.change hf hr (hj.shrink (by rw [dist_self];linarith only [hr₀]))
  have hv := hb.change hg hr (hj.shrink (by linarith only [hx,hr₀,dist_comm x x']))
  rw [he] at hh hu hv
  exact h₀ z hf hg hh _ _ (hb.size hg _) hu hv

end ThirdLocal

end Residual
end Critical.Trajectory.FirstContact.Outer
