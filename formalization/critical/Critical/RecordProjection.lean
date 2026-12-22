import Critical.RecordLaw
import Critical.MaskedLevel
import Critical.Projected

/-! Spectral data at every coarse physical point from the same
mollifier and white noise as the terminal operator. -/
noncomputable section
namespace Critical.Record
open PAM4D FixedMass Readout MeasureTheory Filter Modes
open scoped ENNReal FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 950000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {N L : ℝ} (p : Point N L) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

namespace Point

def model (hg : 0 < p.g) (hg' : p.g ≤ 1) : SpectralModel Ω (p.law φ W) N where
  p := P
  X := p.X φ W
  measurable := p.X_measurable φ W
  law := rfl
  clip := (p.sample φ W).bad N
  g := p.g
  v := (p.sample φ W).basis
  t j z := (p.sample φ W).energy z j
  mt := (p.sample φ W).mt
  A := shifted (p.sample φ W).A p.g
  mem := (p.sample φ W).mem
  eig x j := shifted_eig p.g x _ ((p.sample φ W).eig x.1 j)
  kinetic := (p.sample φ W).kinetic hg hg'
  inverse x _ hn := by
    let d := p.sample φ W
    exact ⟨d.resolver.inverse p.g x,
      d.resolver.inverse_spec p.g x (d.basis x.1) (d.energy x.1)
        (d.mem x.1) (d.eig x.1) hn,rfl⟩

def trace := dampedTrace (fun j z => LowProject.weight N ((p.sample φ W).basis z) j)
    (fun j z => (p.sample φ W).energy z j) p.g

def Stages (C β : ℝ) :=
  TraceChain (normalProduct P : Measure (Ω × ℝ)) (p.trace φ W) N (C*Real.exp (4*β*N))

end Point

/-- Uniform in the ten matrix entries, every cutoff in the corridor,
and every admissible bare mass. All charges for excluding high energies
and translating the spectrum are included. -/
theorem projected {C β B ξ a : ℝ} (L : ℝ) (hC : 160000 ≤ C)
    (hβ : 0 < β) (ha : 0 < a) (hξ : 5*β+a ≤ ξ)
    (hB : 4 + 3*C*Real.exp 2 + C ≤ B ∧ 3*C+2*Wegner.constant*C ≤ B) :
    ∀ᶠ N in atTop, ∀ p : Point N L, p.Stages φ W C β →
      Nonempty (Projected Ω (p.law φ W) B ξ a N) := by
  filter_upwards [coupling_rates hβ,mass_limit L,clip_rate φ W ha,
    eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*(2*a+1))]
    with N hc hm hv hn hn'
  intro p h
  obtain ⟨hg,hg',hg''⟩ := hc p.i p.size
  refine ⟨⟨p.model φ W hg hg',C,β,hC,⟨hβ.le,hg,hg',hn,ha.le⟩,hξ,hg'',
    (p.sample φ W).modes,h,?_,hB⟩⟩
  exact (p.clipping φ W hn (by linarith only [hn']) (hm _ p.mass) hg hg'
    (hv _ p.size) ha).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hC]) (Real.exp_pos _).le)

end Critical.Record
