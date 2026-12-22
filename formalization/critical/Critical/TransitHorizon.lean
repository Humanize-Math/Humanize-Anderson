import Critical.TransitDirect
import Critical.TransitClock
import Critical.AlarmHalfSamples

/-! Every mass in an open segment uses the same physical cutoff
and matrix. The mesh and the lower limit for the principal form
are uniform in the mass and in both observation horizons. -/

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitNamingInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)

open Alarm Alarm.Selection
variable {J A ρ : ℝ} {f : ℕ}


def ShortClock {N : ℝ} (p : Record.Point N q.L) : Prop :=
  matrixCube p.G (1/Real.sqrt N) ∧ |p.i.y*Real.sqrt p.G.det/N-1| ≤ 1/Real.sqrt N

def SafeMasses (J A : ℝ) {N : ℝ} (p : Record.Point N q.L) (l : ℕ) (D : Set ℝ) : Prop :=
  (∀ c ∈ D, |c-1| < J*p.g^2/p.i.ε^2) ∧
  q.ProbesAlong φ W d B s m (BeforeCap P A) p l D

theorem short_probes (hs : SeedRange φ (Seed.copy W 0) d.s.β q.L B) (J A : ℝ) :
    ∀ᶠ l in atTop, ∀ {N : ℝ} (p : Record.Point N q.L), scale l ≤ N → N ≤ 2*scale l →
      q.ShortClock p → ∀ D, (∀ c ∈ D, |c| ≤ q.L*Real.exp (2*N)) →
      q.SafeMasses φ W d B s m J A p l D →
      q.ProbesAlong φ W d B s m (Half.Domain W φ m q.L B J A) p l D := by
  obtain ⟨T,ht⟩ := hs s
  have hh : 0 < 2*(d.s.β/2)/1000 := by have := s.beta; positivity
  have htend : Tendsto Real.sqrt atTop atTop := by
    rw [show Real.sqrt = (fun x : ℝ => x ^ (1/2:ℝ)) from funext Real.sqrt_eq_rpow]
    exact tendsto_rpow_atTop (by norm_num)
  have he := (tendsto_const_nhds (x := (1:ℝ))).div_atTop htend
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop T),
    scale_tendsto.eventually (Shield.fits s.setup m.width.B),
    scale_tendsto.eventually (he.eventually (ge_mem_nhds (lt_min hh
      (show (0:ℝ) < 1/16 by norm_num))))] with l hl hf hk
  intro N p h₁ h₂ hu D hd ha c hc hn r
  have hlo := h₁.trans p.size.length.ge
  have hhi := p.size.length.le.trans h₂
  have hw := (ht _ hl p.i hlo hhi p.size.strength).1
  let z : Record.Point N q.L := { p with c := c, mass := hd c hc }
  have hb := (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (scale_pos l))
    (Real.sqrt_le_sqrt h₁)).trans hk
  have hG : matrixCube z.G (1/16) := fun i j => (hu.1 i j).trans (le_min_iff.mp hb).2
  refine ⟨ha.2 c hc hn r,N,scale l,z,r,hw,hf p.i hlo,Seed.recorded_principal z hG,
    ha.1 c hc,?_,?_,?_⟩
  · rw [z.size.length]
    exact hu.2.trans (le_min_iff.mp hb).1
  · rw [z.size.length]
    exact hu.1
  · rw [z.size.length]

end Critical.Trajectory.Chart
