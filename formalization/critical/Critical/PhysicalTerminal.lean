import Critical.Projected
import Critical.Resampling
import Critical.Clip
import Critical.TerminalRates
import Critical.Trajectory

/-! The terminal operator is the actual physical inverse. Its probability
space, its real kernel, the constant Gaussian shift and the clipping event
are constructed here. The exceptional set includes any pole of the selected
inverse version. Those poles have zero mass. -/
noncomputable section
namespace Critical.TerminalSpectrum
open PAM4D FixedMass MeasureTheory Filter Topology Resampling
open scoped ENNReal InnerProductSpace FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (c N : ℝ)

/-- Only the eigenbasis of the unshifted residual is selected. -/
structure Selection where
  basis : ∀ ω, Elliptic.Basis i (residual φ W i ω)
  mt : ∀ j, Measurable (fun ω => (basis ω).t j)
  modes : ∀ j k, Measurable (fun ω => ⟪torusOperatorMode 1 k, (basis ω).u j⟫_ℂ)

def largeNoise := {x : Ω × ℝ | Real.exp (6*N)/2 <
  ‖torusScaledNoiseOperator (coupling i.strength i.ε : ℂ) (field φ W i x)‖}

def poles := {x : Ω × ℝ | ¬IsUnit (fixedMassFactor 1 zero_lt_one i.strength i.ε
  (c-1) (field φ W i x))}

variable {φ W i}

def model (s : Selection φ W i) (hm : |c-1| ≤ Real.exp (6*N)/2) :
    SpectralModel Ω (physicalLaw φ W i c) N where
  p := P
  X := Resampling.X φ W i c
  measurable := X_measurable φ W i c
  law := X_law φ W i c
  clip := largeNoise φ W i N ∪ poles φ W i c
  g := coupling i.strength i.ε
  v ω := (s.basis ω).u
  t j ω := (s.basis ω).t j + c
  mt j := (s.mt j).add_const _
  A x := fixedMassOperator 1 i.strength i.ε (c-1) (field φ W i x)
  mem ω := (s.basis ω).mem
  eig x := (s.basis x.1).shift c x.2
  kinetic x hx := by
    refine SpectralModel.physical_kinetic _ _ _ _ ?_
    have h : ‖torusScaledNoiseOperator (coupling i.strength i.ε : ℂ) (field φ W i x)‖ ≤
        Real.exp (6*N)/2 := le_of_not_gt (fun h => hx (Or.inl h))
    linarith only [hm,h]
  inverse x hx _ := by
    have hu : IsUnit (fixedMassFactor 1 zero_lt_one i.strength i.ε (c-1) (field φ W i x)) :=
      Classical.byContradiction fun h => hx (Or.inr h)
    exact ⟨_, fixedMassInverseVersion_isDomainInverse 1 zero_lt_one i.strength i.ε (c-1) _ hu,rfl⟩

def trace (s : Selection φ W i) :=
  dampedTrace (fun j ω => LowProject.weight N (s.basis ω).u j)
    (fun j ω => (s.basis ω).t j + c) (coupling i.strength i.ε)

/-- Clipped insertion stages and local single-site comparisons. -/
def Stages (C β : ℝ) (s : Selection φ W i) :=
  TraceChain (normalProduct P : Measure (Ω × ℝ)) (trace c N s) N (C*Real.exp (4*β*N))

variable {c N} {C B ξ a β : ℝ}

theorem projected (s : Selection φ W i) (hm : |c-1| ≤ Real.exp (6*N)/2)
    (hp : 1 ≤ N ∧ 0 < coupling i.strength i.ε ∧ coupling i.strength i.ε ≤ 1 ∧
      (coupling i.strength i.ε)⁻¹ ≤ Real.exp (β*N))
    (hclip : (P : Measure Ω).real {ω | Real.exp (6*N)/2 <
      ‖torusScaledNoiseOperator (coupling i.strength i.ε : ℂ) (φ.sample W i.ε ω)‖} ≤ Real.exp (-a*N))
    (hC : 160000 ≤ C) (hβ : 0 < β) (ha : 0 < a)
    (hξ : 5*β+a ≤ ξ) (hB : 4 + 3*C*Real.exp 2 + C ≤ B ∧ 3*C+2*Wegner.constant*C ≤ B)
    (stages : Stages c N C β s) :
    Nonempty (Projected Ω (physicalLaw φ W i c) B ξ a N) := by
  refine ⟨⟨model c N s hm,C,β,hC,⟨hβ.le,hp.2.1,hp.2.2.1,hp.1,ha.le⟩,
    hξ,hp.2.2.2,s.modes,stages,?_,hB⟩⟩
  let μ : Measure (Ω × ℝ) := normalProduct P
  have hn : μ.real (poles φ W i c) = 0 := by
    rw [Measure.real, show μ (poles φ W i c) = 0 from nonunit_null φ W i c, ENNReal.toReal_zero]
  have hl : μ.real (largeNoise φ W i N) ≤ Real.exp (-a*N) :=
    (Resampling.tail φ W i (Real.exp (6*N)/2)).trans_le hclip
  refine (measureReal_union_le (μ := μ) (largeNoise φ W i N) (poles φ W i c)).trans ?_
  rw [hn,add_zero]
  exact hl.trans (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith only [hC] : 1 ≤ C))

end Critical.TerminalSpectrum
