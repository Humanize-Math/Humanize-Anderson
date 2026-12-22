import Critical.SeedTests
import Critical.SeedLimit

/-! The two physical operators enter the same construction at the same
clipping threshold. The reference symbol is the identity at the physical
cutoff and the current kinetic matrix at an earlier record. -/
noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory Modes Readout Filter
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 450000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β N L : ℝ} (q : Plan β)

def Physical (L B : ℝ) (i : Cutoff) (c : ℝ) : Prop :=
  Tested (normalProduct P : Measure (Ω × ℝ)) q (L+1) B (scale i.last) i
    (i.y/i.length - 1) (sample φ W B i c free) (matrixHeat 1 (by
      intro j k
      rw [sub_self,abs_zero]
      norm_num))

def Recorded (B : ℝ) (p : Record.Point N L) : Prop :=
  Tested (normalProduct P : Measure (Ω × ℝ)) q (L+1) B N p.i
    (p.i.y*Real.sqrt p.G.det/N - 1) (sample φ W B p.i p.c p.kinetic)
    (matrixHeat p.G (matrixCube_of_upper p.symm p.cube))

def Ready (L B N : ℝ) (i : Cutoff) : Prop :=
  Start φ W q.setup (L+1) B N i ∧
    q.setup.potential/micro (L+1) B i ≤ Real.exp (6*N)

theorem ready {β L : ℝ} (hL : 0 ≤ L) :
    ∀ᶠ B in atTop, ∀ q : Plan β, ∃ T : ℝ, ∀ N ≥ T, ∀ i : Cutoff, N ≤ i.length →
      i.length ≤ 2*N → i.strength ≤ 2*Real.pi → Ready φ W q L B N i := by
  obtain ⟨B₀,h₀,h⟩ := start_large (β := β) φ W
  filter_upwards [eventually_ge_atTop B₀] with B hB
  intro q
  have hp := add_nonneg hL zero_le_one
  obtain ⟨T,hT⟩ := h B hB q.setup (L+1) hp
  obtain ⟨U,hU⟩ := eventually_atTop.mp (micro_cost hp (h₀.trans_le hB) q.setup.bound)
  refine ⟨max T U,?_⟩
  intro N hN i hi hu hs
  obtain ⟨ha,hb⟩ := max_le_iff.mp hN
  exact ⟨hT N ha i hi hu hs,hU N hb i hu⟩

variable {φ W q} {B : ℝ}

theorem Physical.layers {i : Cutoff} {c : ℝ} (z : Physical φ W q L B i c)
    (h : Ready φ W q L B (scale i.last) i) (hm : |c-1| ≤ (L+1)/i.ε^2)
    (hx : |i.y/i.length - 1| ≤ 2*β/1000) :
    Nonempty (TerminalSpectrum.Layers φ W i c (scale i.last) q.setup.C β) :=
  Tested.layers z h.1 h.2 free_principal hm hx _ (terminal φ W i c)

theorem Recorded.layers {p : Record.Point N L} (z : Recorded φ W q B p)
    (h : Ready φ W q L B N p.i) (hg : matrixCube p.G (1/16))
    (hx : |p.i.y*Real.sqrt p.G.det/N - 1| ≤ 2*β/1000) :
    Nonempty (p.Layers φ W q.setup.C β) :=
  Tested.layers z h.1 h.2 (recorded_principal p hg) (point_mass p.size.length p.mass)
    hx _ (physical φ W p)

end Critical.Seed
