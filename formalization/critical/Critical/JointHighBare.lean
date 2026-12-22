import Critical.JointHighFew

/-! Compact unheated probes at a bounded distance from the initial
scale. Evaluate the unclipped contribution and separate its deterministic
mass term before passing to the moving limit. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}

open Direct
open scoped ComplexConjugate

variable {ω : ℕ → Space Ω} {R : Point.High.Inverse} {d : ℕ} {h : EuclideanRealL2}

def initial (b : Look Ω m) (z : Space Ω) (u y : EuclideanRealL2) : ℝ :=
  let w := b.window z
  radiusTime b.x*(⟪w.view.adjoint u,-(b.a.pre 0).V z (w.view.adjoint y)⟫_ℂ).re

def compactFamily (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (v : ℕ → Look Ω m) (a : Direct.List)
    (n : ℕ) (z : Space Ω) (i : ℕ) :=
  Alarm.raw φ (Seed.copy W 0) (v n).a.i (((v n).window z).testC (a.pair i)) z

private theorem unclipped (z : Space Ω) {c : ℝ}
    (hc : b.a.Born W φ L B c)
    (hu : z ∉ changed φ (Seed.copy W 0) B b.a.i) :
    (b.a.pre 0).V z =
      -(torusMultiplication (rawPotential b.a.i.strength b.a.i.ε
        (Resampling.field φ (Seed.copy W 0) b.a.i z)) - ((c-1:ℝ):ℂ) • (1:UnitTorusOperator)) := by
  have h : clampedPotential B b.a.i.strength b.a.i.ε (Resampling.field φ
      (Seed.copy W 0) b.a.i z) = rawPotential b.a.i.strength b.a.i.ε
        (Resampling.field φ (Seed.copy W 0) b.a.i z) := not_not.mp hu
  have h' : (b.a.pre 0).V z = -initialEffectivePotential B b.a.i.strength b.a.i.ε (c-1)
      (Resampling.field φ (Seed.copy W 0) b.a.i z) := by
    have hg (p : Course (Space Ω) m) (hp : p.Born W φ L B c) :
        (p.pre 0).V z = -initialEffectivePotential B p.i.strength p.i.ε (c-1)
          (Resampling.field φ (Seed.copy W 0) p.i z) := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := hp
      rfl
    exact hg _ hc
  rw [h',initialEffectivePotential,h]
  congr 1
  change torusMultiplicationCLM (_ - _) = _
  rw [map_sub,torusMultiplicationCLM_apply,torusMultiplicationCLM_apply,torusMultiplication_const]
  rfl

theorem initial_pair (z : Space Ω) {c : ℝ} (hc : b.a.Born W φ L B c)
    (hu : z ∉ changed φ (Seed.copy W 0) B b.a.i) (k l : RareWeakPDETest)
    (h₁ : tsupport k.value ⊆ rareCenteredOpenCell (b.window z).L)
    (h₂ : tsupport l.value ⊆ rareCenteredOpenCell (b.window z).L) :
    b.initial z k.asLp l.asLp =
      Alarm.raw φ (Seed.copy W 0) b.a.i ((b.window z).testC (Direct.prod k l)) z -
        radiusTime b.x * (c-1)*⟪k.asLp,l.asLp⟫_ℝ := by
  let w := b.window z
  have he := ((b.window z).real_test l h₂).2
  rw [initial,unclipped z hc hu,ContinuousLinearMap.neg_apply,neg_neg,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
    inner_sub_right,inner_smul_right,Complex.sub_re,Complex.re_ofReal_mul,
    (b.window z).lift_pair k.asLp ((b.window z).view.adjoint l.asLp),he,mul_sub,
    ← mul_assoc (radiusTime b.x) (c-1)]
  exact congrArg (· - radiusTime b.x*(c-1)*⟪k.asLp,l.asLp⟫_ℝ) (Direct.noise w k l h₁ h₂ _ _ _)

theorem initial_entries (hv : ∀ n, (v n).Valid W φ L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (hj : ∀ n, (v n).j ≤ d) (a : Direct.List)
    (hu : ∀ᶠ n in atTop, ω n ∉ changed φ (Seed.copy W 0) B (v n).a.i)
    (ht : ∀ i, Tendsto (fun n => compactFamily W φ v a n (ω n) i) atTop
      (𝓝 ⟪a.test i,h⟫_ℝ)) (i j : ℕ) :
    let k := a.probe i
    let l := a.probe j
    Tendsto (fun n => (v n).initial (ω n) k.asLp l.asLp) atTop (𝓝 (Direct.charge h k l.asLp)) := by
  intro k l
  choose c hc hmass using fun n => (hv n).record.born
  have hp := period hv hN ω
  have hh := (ht (Nat.pair i j)).sub ((negligible_mass hv hN hj hmass).mul_const ⟪k.asLp,l.asLp⟫_ℝ)
  rw [zero_mul,sub_zero] at hh
  have he : a.pair (Nat.pair i j) = Direct.prod k l := by
    simp only [Direct.List.pair,Nat.unpair_pair]
    rfl
  rw [charge_prod,← he]
  refine hh.congr' ?_
  filter_upwards [hu,eventually_support_subset_rareCenteredOpenCell hp k,
    eventually_support_subset_rareCenteredOpenCell hp l] with n hn hk hl
  dsimp only [compactFamily]
  rw [he,initial_pair _ (hc n) hn k l hk hl]

end PointCut.Look
end Critical.Shield.Method
