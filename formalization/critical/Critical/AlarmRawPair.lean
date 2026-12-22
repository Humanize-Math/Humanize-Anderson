import Critical.AlarmRawList
import Critical.AlarmMassBase

/-! The projection used in the Gaussian estimate is exactly the
quadratic pairing of the unclipped initial field, including the
observation centre and with the constant mass separated. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Direct
variable {b : Visit (law P : Measure (Space Ω)) scope} {ω : Space Ω} {c : ℝ}

def pair (b : Visit (law P : Measure (Space Ω)) scope) (ω : Space Ω)
    (u v : EuclideanRealL2) : ℝ :=
  let w := b.site.window ω
  b.time*(⟪w.view.adjoint u,-(b.p.pre 0).V ω (w.view.adjoint v)⟫_ℂ).re

theorem noise (w : Window) (k l : RareWeakPDETest)
    (h₁ : tsupport k.value ⊆ rareCenteredOpenCell w.L)
    (h₂ : tsupport l.value ⊆ rareCenteredOpenCell w.L)
    (s ε : ℝ) (F : FieldSample) :
    w.t * (⟪w.view.adjoint k.asLp,
      torusMultiplication (rawPotential s ε F) (w.view.adjoint l.asLp)⟫_ℂ).re =
      rawTest (coupling s ε) (w.testC (prod k l)) F := by
  have h₃ : tsupport (prod k l).value ⊆ rareCenteredOpenCell w.L :=
    (tsupport_mul_subset_left.trans h₁)
  have hr (u v : UnitTorusL2) :
      (⟪u,v⟫_ℂ).re = ∫ y, (⟪u y,v y⟫_ℂ).re := by
    rw [L2.inner_def]
    exact (integral_re (𝕜 := ℂ) (L2.integrable_inner u v)).symm
  rw [hr,rawTest,
    ← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [w.test_lift k h₁,w.test_lift l h₂,
    torusMultiplication_coe (rawPotential s ε F) (w.view.adjoint l.asLp)] with y hy hz ht
  rw [ht,hy,hz,RCLike.inner_apply, w.testC_eq _ h₃,w.testC_eq _ h₁,w.testC_eq _ h₂]
  change w.t * ((((coupling s ε * (F y).re:ℝ):ℂ) *
    ((w.t⁻¹*l.value (w.point y):ℝ):ℂ)) * conj ((w.t⁻¹*k.value (w.point y):ℝ):ℂ)).re = _
  rw [Complex.conj_ofReal,← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re]
  simp only [prod,Pi.mul_apply]
  have hw := w.pos
  field_simp
  ring

theorem initial_form (hc : b.p.Born W φ L B c)
    (hu : ω ∉ changed φ (Seed.copy W 0) B b.p.i) :
    (b.p.pre 0).V ω =
      -(torusMultiplication (rawPotential b.p.i.strength b.p.i.ε
        (Resampling.field φ (Seed.copy W 0) b.p.i ω)) - ((c-1:ℝ):ℂ) • (1:UnitTorusOperator)) := by
  have h : clampedPotential B b.p.i.strength b.p.i.ε (Resampling.field φ
      (Seed.copy W 0) b.p.i ω) = rawPotential b.p.i.strength b.p.i.ε
        (Resampling.field φ (Seed.copy W 0) b.p.i ω) := not_not.mp hu
  have h' : (b.p.pre 0).V ω = -initialEffectivePotential B b.p.i.strength b.p.i.ε (c-1)
      (Resampling.field φ (Seed.copy W 0) b.p.i ω) := by
    have hg (p : Course (Space Ω) m) (hp : p.Born W φ L B c) :
        (p.pre 0).V ω = -initialEffectivePotential B p.i.strength p.i.ε (c-1)
          (Resampling.field φ (Seed.copy W 0) p.i ω) := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := hp
      rfl
    exact hg _ hc
  rw [h',initialEffectivePotential,h]
  congr 1
  change torusMultiplicationCLM (_ - _) = _
  rw [map_sub,torusMultiplicationCLM_apply,torusMultiplicationCLM_apply,
    torusMultiplication_const]
  rfl

theorem pair_eq (hc : b.p.Born W φ L B c)
    (hu : ω ∉ changed φ (Seed.copy W 0) B b.p.i) (k l : RareWeakPDETest)
    (h₁ : tsupport k.value ⊆ rareCenteredOpenCell (b.site.window ω).L)
    (h₂ : tsupport l.value ⊆ rareCenteredOpenCell (b.site.window ω).L) :
    pair b ω k.asLp l.asLp =
      raw φ (Seed.copy W 0) b.p.i ((b.site.window ω).testC (prod k l)) ω -
        b.time * (c-1)*⟪k.asLp,l.asLp⟫_ℝ := by
  let w := b.site.window ω
  have he := ((b.site.window ω).real_test l h₂).2
  rw [pair,initial_form hc hu,ContinuousLinearMap.neg_apply,neg_neg,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
    inner_sub_right,inner_smul_right,Complex.sub_re,Complex.re_ofReal_mul,
    (b.site.window ω).lift_pair k.asLp ((b.site.window ω).view.adjoint l.asLp),he,mul_sub,
    ← mul_assoc b.time (c-1)]
  exact congrArg (· - b.time*(c-1)*⟪k.asLp,l.asLp⟫_ℝ) (noise w k l h₁ h₂ _ _ _)

end Direct
end Critical.Shield.Alarm
