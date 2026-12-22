import Critical.OriginInitial
import Critical.ContactFrozen

/-! Remove the two exterior Green factors in the physical first variation.
These are identities for each sample, before averaging or taking norms. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "State" => Trajectory.Body
local notation "I" => Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ) (z : Z)
local notation "e" => torusOperatorMode 1

def shortAt (k : I) := cutoffGreenSymbol a.S (a.a.ω k)

theorem short_pos (k : I) : 0 < shortAt a k :=
  cutoffGreenSymbol_pos (RealAxis.HeatSymbol.time_pos _) (a.a.pos k)

def plane (k : I) : UnitTorusDomain :=
  ⟨e k, by
    have hh := a.frozen_free.inDomain (e k)
    rw [a.a.shortGreen_mode] at hh
    have h : (shortAt a k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (short_pos a k).ne'
    have hc := UnitTorusDomain.smul_mem (shortAt a k : ℂ)⁻¹ hh
    change (shortAt a k : ℂ)⁻¹ • (shortAt a k : ℂ) • e k ∈ _ at hc
    rw [inv_smul_smul₀ h] at hc
    exact hc⟩

def correctionAt (k : I) : UnitTorusDomain :=
  ⟨a.a.shortGreen a.s (a.field z (e k)),a.frozen_free.inDomain _⟩

def waveAt (k : I) : UnitTorusDomain := plane a k + correctionAt a z k

theorem green_plane (k : I) :
    a.G z (e k) = (shortAt a k : ℂ) • (waveAt a z k : UnitTorusL2) := by
  have he : a.G z - a.a.shortGreen a.s =
      a.a.shortGreen a.s * a.field z * a.a.shortGreen a.s :=
    Contact.screened_expansion a.frozen_free (a.inverse z) (a.screened_add z)
  rw [sub_eq_iff_eq_add'.mp he,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,
    a.a.shortGreen_mode,map_smul,ContinuousLinearMap.mul_apply]
  exact (smul_add (shortAt a k : ℂ) (e k) (a.a.shortGreen a.s (a.field z (e k)))).symm

theorem lift_plane (k : I) :
    lift a z (e k) = (shortAt a k : ℂ) • waveAt a z k :=
  Subtype.ext (green_plane a z k)

theorem obs_real (k : I) (D : UnitTorusOperator) :
    obs k D = (⟪D (e k),e k⟫_ℂ).re := by
  change (⟪e k,D (e k)⟫_ℂ).re = _
  rw [← inner_conj_symm (e k),Complex.conj_re]

def testingAt (v : State) (D : UnitTorusOperator) (f : UnitTorusDomain) :=
  -(⟪kineticJet v f + D (f : UnitTorusL2),(f : UnitTorusL2)⟫_ℂ).re

theorem factor_response (v : State) (D : UnitTorusOperator) (k : I) :
    (a.base^2/(shortAt a k)^2)*obs k (sandwich a z v D) =
      testingAt v D (waveAt a z k) := by
  have hp := a.base_pos
  have hq := short_pos a k
  rw [obs_real,sandwich_pairing,lift_plane,green_plane,map_smul,map_smul,← smul_add,
    inner_smul_left,Complex.conj_ofReal,inner_smul_right,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul,testingAt]
  field_simp
  ring

end Critical.Shield.Method.Vary.Gauge.Shot
