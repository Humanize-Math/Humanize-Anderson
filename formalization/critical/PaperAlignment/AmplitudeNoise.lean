import PaperAlignment.AmplitudeAxes
import Critical.AnnulusFreeCoordinates

/-! Signed permutations of the microscopic test, for countably many
observations of the same white noise. -/
noncomputable section
namespace Critical.Amplitude
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 760000

open TwoLoop.Return.Difference TwoLoop.Physical Tangent.Match Lifts
open Shield.Pulse
open scoped InnerProductSpace
open Tangent.FreeSum TopologicalSpace
open scoped ContinuousMap
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {ε : ℝ} (r : Axes)

def SymmetricKernel (φ : UnitTorusMollifier) : Prop :=
  ∀ r : Axes, ∀ x : PAM4D.Coordinates 4, φ.φ (r.act x) = φ.φ x

def onTorus : C(UnitTorus,UnitTorus) := ⟨r.act, by
  apply continuous_pi
  intro i
  simp only [Axes.act]
  cases r.2 i <;> simp <;> fun_prop⟩

theorem onTorus_preserving : MeasurePreserving (onTorus r) (volume : Measure UnitTorus) volume :=
  r.act_preserving

def rotateNoise : RealTorusL2 →ₗᵢ[ℝ] RealTorusL2 :=
  Lp.compMeasurePreservingₗᵢ ℝ (onTorus r) (onTorus_preserving r)

theorem periodic_action (hφ : SymmetricKernel φ) (x : UnitTorus) (ε : ℝ) :
    torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) (r.act x) =
    torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) x := by
  apply Complex.ofReal_injective
  rw [torusRealMollifier_cast,torusRealMollifier_cast]
  obtain ⟨y,rfl⟩ : ∃ y, torusProjection4 1 y = x := ⟨_,torusProjection4_representative 1 x⟩
  rw [r.act_proj,torusPeriodizedMollifier_projection,torusPeriodizedMollifier_projection]
  unfold mollifierPeriodize
  rw [← (r.equiv ℤ).tsum_eq (f := fun k =>
    (realMollifierDilation4 ε φ.φ (r.act y + gridPoint 1 k) : ℂ))]
  apply tsum_congr
  intro k
  change (realMollifierDilation4 ε φ.φ (r.act y + gridPoint 1 (r.act k)) : ℂ) =
    (realMollifierDilation4 ε φ.φ (y + gridPoint 1 k) : ℂ)
  rw [← r.act_grid,← r.act_add,realMollifierDilation4,realMollifierDilation4,
    ← r.act_smul,hφ]

theorem test_action (hφ : SymmetricKernel φ) (hε : 0 < ε) (x : UnitTorus) :
    rotateNoise r (φ.test hε (r.act x)) = φ.test hε x := by
  refine isometric_samples φ hε (onTorus r) (onTorus_preserving r) ?_ x
  intro u v
  simp only [onTorus,ContinuousMap.coe_mk,← r.act_sub,periodic_action r hφ]

variable {r}
theorem sample_action (π : Coupling W (rotateNoise r)) (i : ℕ)
    (hφ : SymmetricKernel φ) (hε : 0 < ε) :
    ∀ᵐ p ∂π.law, φ.sample W ε (p.2 i) = (φ.sample W ε (p.1 i)).comp (onTorus r) := by
  let T := denseSeq UnitTorus
  have hh (n : ℕ) :
      ∀ᵐ p ∂π.law, φ.sample W ε (p.2 i) (T n) = φ.sample W ε (p.1 i) (r.act (T n)) := by
    have hu := π.test i (φ.test hε (r.act (T n)))
    rw [test_action r hφ] at hu
    filter_upwards [hu,((Seed.projection P i).comp π.left).quasiMeasurePreserving.ae
      (φ.sample_ae W hε (r.act (T n))),((Seed.projection P i).comp π.right).quasiMeasurePreserving.ae
      (φ.sample_ae W hε (T n))] with p hp h₁ h₂
    exact h₂.trans ((congrArg Complex.ofReal hp).trans h₁.symm)
  filter_upwards [ae_all_iff.mpr hh] with p hp
  apply ContinuousMap.coe_injective
  apply (denseRange_denseSeq UnitTorus).equalizer (ContinuousMap.continuous _)
    (ContinuousMap.continuous _)
  exact funext hp

#print axioms sample_action
end Critical.Amplitude
