import Critical.TransitTangentFree

noncomputable section
namespace Critical.Shield.Method.Vary.Lens
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Trajectory.FirstContact RealAxis.HeatSymbol
open scoped FixedMass NNReal InnerProductSpace
local instance transitTangentResolveInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 820000


abbrev Triple := Operator × Operator × Operator

def zeroHeat (p : Triple) := (1:Operator) - p.2.1*p.2.1
def screenedFactor (p : Triple) := Ring.inverse (zeroHeat p)*p.1 + p.2.2*free.G
def short (p : Triple) := free.G * Ring.inverse (screenedFactor p)

def effectiveV (p : Triple) :=
  -(p.2.1 * (-p.2.2 + p.2.2*short p*p.2.2) * p.2.1)

def dampFactor (σ : ℝ) (p : Triple) :=
  p.1 + effectiveV p*free.G - (Complex.I*(σ:ℂ)) • free.G

def response (σ : ℝ) (p : Triple) := free.G * Ring.inverse (dampFactor σ p)

variable {Y : Type} [MeasurableSpace Y] {β σ : ℝ} (d : Contact Y β) (z : Y)

def triple : Triple := (principal d.b.ref,d.P,d.b.V z)

theorem short_spec :
    IsUnit (screenedFactor (triple d z)) ∧ d.G z = short (triple d z) := by
  apply normalized (d.inverse z)
  intro f
  let U := (1 - d.P*d.P : Operator)
  have he : U (d.a.screened d.s d.a.D (lift f)) = principal d.b.ref f := by
    rw [principal_apply,d.principal]
    exact cancel _ _ _
  rw [d.screened_add]
  change Ring.inverse U (principal d.b.ref f) + d.b.V z (free.G f) = _
  rw [← he,← ContinuousLinearMap.mul_apply,Ring.inverse_mul_cancel _ (heat_unit d)]
  rfl

theorem effective_spec : effectiveV (triple d z) = d.d.V z := by
  rw [potential,effectiveV,← (short_spec d z).2]
  rfl

theorem damp_spec (hσ : 0 < σ) :
    IsUnit (dampFactor σ (triple d z)) ∧ d.d.atDamping σ z = response σ (triple d z) := by
  apply normalized (d.d.atDamping_spec σ hσ z)
  intro f
  rw [dampFactor,effective_spec]
  rfl

private theorem invertible_at {T : Operator} (h : IsUnit T) :
    ContDiffAt ℝ 1 Ring.inverse T := by
  obtain ⟨u,rfl⟩ := h
  exact contDiffAt_ringInverse ℝ u

theorem response_smooth (hσ : 0 < σ) : ContDiffAt ℝ 1 (response σ) (triple d z) := by
  let p := triple d z
  have hw : ContDiffAt ℝ 1 (fun t : Triple => t.1) p := contDiffAt_fst
  have hp : ContDiffAt ℝ 1 (fun t : Triple => t.2.1) p := contDiffAt_snd.fst
  have hv : ContDiffAt ℝ 1 (fun t : Triple => t.2.2) p := contDiffAt_snd.snd
  have hj : ContDiffAt ℝ 1 zeroHeat p := contDiffAt_const.sub (hp.mul hp)
  have hJ : IsUnit (zeroHeat p) := heat_unit d
  have ht : ContDiffAt ℝ 1 screenedFactor p :=
    (((invertible_at hJ).comp p hj).mul hw).add (hv.mul contDiffAt_const)
  have hs : ContDiffAt ℝ 1 short p :=
    contDiffAt_const.mul ((invertible_at (short_spec d z).1).comp p ht)
  have he : ContDiffAt ℝ 1 effectiveV p :=
    ((hp.mul (hv.neg.add ((hv.mul hs).mul hv))).mul hp).neg
  have hf : ContDiffAt ℝ 1 (dampFactor σ) p :=
    (hw.add (he.mul contDiffAt_const)).sub contDiffAt_const
  exact contDiffAt_const.mul ((invertible_at (damp_spec d z hσ).1).comp p hf)

end Critical.Shield.Method.Vary.Lens
