import Critical.TransitTangentTest
import Critical.SpatialTop
import Critical.RadialCompareFixed

noncomputable section
namespace Critical.Shield.Method.Vary.Lens
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Trajectory.FirstContact RealAxis.HeatSymbol
open scoped FixedMass NNReal InnerProductSpace
local instance transitFreezeOriginInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 820000


/-- Only the observation at the far end of the actual physical path is frozen. -/
def terminalFactor (s : ℝ) (p : Triple) :=
  p.1 + (p.2.2 + Screen.iso.L s) * free.G

def terminalGreen (s : ℝ) (p : Triple) := free.G * Ring.inverse (terminalFactor s p)

def terminalV (s : ℝ) (p : Triple) :=
  -(Screen.iso.F s * (terminalGreen s p - Screen.iso.shortGreen s)*Screen.iso.F s)

def terminalDamp (s σ : ℝ) (p : Triple) :=
  principal free + terminalV s p * free.G - (Complex.I*(σ:ℂ)) • free.G

def terminal (s σ : ℝ) (p : Triple) := free.G * Ring.inverse (terminalDamp s σ p)

def pinnedTest (s σ : ℝ) (f : Fourier → ℝ) (p : Triple) := f (image (terminal s σ p))

variable {Y : Type} [MeasurableSpace Y] {β σ Z : ℝ} (d : Contact Y β) (z : Y)
  (ha : Screen.Near d.a β) (hd : β ≤ 1) {f : Fourier → ℝ}

def endModel : Sample Y :=
  Screen.iso.effective d.s d.b d.fixedG (d.fixed_measurable ha hd)
    (fun z => (d.fixed_spec ha hd z).1) free

include ha hd
theorem terminal_spec :
    IsUnit (terminalFactor d.s (triple d z)) ∧ d.fixedG z = terminalGreen d.s (triple d z) := by
  apply normalized (d.fixed_spec ha hd z).1
  intro u
  change d.b.ref.D (lift u) + (d.b.V z (free.G u) + Screen.iso.L d.s (free.G u)) =
    d.b.ref.D (lift u) + d.b.V z (free.G u) + Screen.iso.L d.s (free.G u)
  rw [add_assoc]

theorem terminal_damp (hσ : 0 < σ) :
    IsUnit (terminalDamp d.s σ (triple d z)) ∧
    (endModel d ha hd).atDamping σ z = terminal d.s σ (triple d z) := by
  apply normalized ((endModel d ha hd).atDamping_spec σ hσ z)
  intro u
  rw [terminalDamp,terminalV,← (terminal_spec d z ha hd).2]
  rfl

theorem terminal_smooth (hσ : 0 < σ) : ContDiffAt ℝ 1 (terminal d.s σ) (triple d z) := by
  have inv {T : Operator} (h : IsUnit T) : ContDiffAt ℝ 1 Ring.inverse T := by
    obtain ⟨u,rfl⟩ := h
    exact contDiffAt_ringInverse ℝ u
  let p := triple d z
  have hw : ContDiffAt ℝ 1 (fun t : Triple => t.1) p := contDiffAt_fst
  have hv : ContDiffAt ℝ 1 (fun t : Triple => t.2.2) p := contDiffAt_snd.snd
  have ht : ContDiffAt ℝ 1 (terminalFactor d.s) p :=
    hw.add ((hv.add contDiffAt_const).mul contDiffAt_const)
  have he : ContDiffAt ℝ 1 (terminalGreen d.s) p :=
    contDiffAt_const.mul ((inv (terminal_spec d z ha hd).1).comp p ht)
  have hh : ContDiffAt ℝ 1 (terminalV d.s) p :=
    ((contDiffAt_const.mul (he.sub contDiffAt_const)).mul contDiffAt_const).neg
  have hf : ContDiffAt ℝ 1 (terminalDamp d.s σ) p :=
    (contDiffAt_const.add (hh.mul contDiffAt_const)).sub contDiffAt_const
  exact contDiffAt_const.mul ((inv (terminal_damp d z ha hd hσ).1).comp p hf)

theorem pinned_smooth (hσ : 0 < σ) (hf : RealAxis.Controlled Z f) :
    ContDiffAt ℝ 1 (pinnedTest d.s σ f) (triple d z) := by
  have hh : ContDiff ℝ 1 f := hf.smooth.of_le (by simp)
  have he : ContDiff ℝ 1 image := image.contDiff
  exact hh.contDiffAt.comp _ (he.contDiffAt.comp _ (terminal_smooth d z ha hd hσ))

theorem seen (h : d.s = Critical.Budget.a * Z) :
    Seed.View.observed (d.b.A z) Screen.iso Z =
      (endModel d ha hd).atDamping (dampRate Z) z := by
  have hr {A : Hamiltonian} {R : Operator} (hi : IsDomainInverse A R) : resolved A = R := by
    have hu : ∃ S, IsDomainInverse A S := ⟨R,hi⟩
    rw [resolved,dif_pos hu,hu.choose_spec.unique hi]
  have hD : free.D = Screen.iso.D := by
    rw [Spatial.iso_eq]
    exact matrixKinetic_eq_heat Spatial.identityCube
  unfold Seed.View.observed
  dsimp only
  rw [← h,← show d.fixedOp z = Screen.iso.screened d.s (d.b.A z) from rfl,hr (d.fixed_spec ha hd z).1,← hD]
  exact hr ((endModel d ha hd).atDamping_spec _ (Real.exp_pos _) z)

end Critical.Shield.Method.Vary.Lens
