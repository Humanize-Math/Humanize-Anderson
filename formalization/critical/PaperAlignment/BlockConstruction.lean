import PaperAlignment.BlockComplete
import Critical.MeanBasis

/-! Explicit witness for the finite probes and for the entire mesh
construction. The remaining strip condition is the deterministic mean
bound on the original path. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000

variable {β : ℝ}
open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
open Method Method.Vary Alarm.OffBall Alarm.OffBall.Source Method.MeanPath Reset

/-- An admissible physical recorded point at scale N. -/
def PointBounds {N L : ℝ} (p : Record.Point N L) (β J : ℝ) : Prop :=
  |p.c-1| < J*p.g^2/p.i.ε^2 ∧
  |p.i.y*Real.sqrt p.G.det/p.i.length - 1| ≤ 2*β/1000 ∧
  matrixCube p.G (1/Real.sqrt p.i.length)

/-- All meshes with the recorded physical parameters can be used, with
a common constant. The same schedule is used for both inverses. -/
def PointBlocks (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) {q : Plan β} (m : Method q.setup) (B A J C b N L : ℝ) (s : ℕ) : Prop :=
  ∀ p : Record.Point N L, PointBounds p β J →
  ∃ h : Start φ (Seed.copy Wn 0) q.setup (L+1) B N p.i,
    Nonempty (Mesh q.setup N (micro (L+1) B p.i)) ∧
    ∀ r : Mesh q.setup N (micro (L+1) B p.i),
      r.Below (m.track Wn φ q p r h) (A*p.i.variance) r.k →
      BlockTail P (Alarm.physical Wn φ m (L+1) B N p.i p.c
        (p.i.y*Real.sqrt p.G.det/p.i.length - 1)
        (matrixCube_of_upper p.symm p.cube) h.good.2.1.1 r) (Real.exp (-b*N)) C s

theorem point_blocklem (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L : ℝ) (hl : 0 ≤ L)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), Family m → 103 < m.H →
    β ≤ 10*q.δ → q.δ ≤ β → ∀ A J : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, β < b → b ≤ 1 →
    ∀ s : ℕ, ∀ᶠ N in atTop, PointBlocks Wn φ m B A J C b N L s := by
  filter_upwards [paper_blocklem Wn φ L (by linarith) hu,
    Seed.ready (β := β) φ (Seed.copy Wn 0) hl] with B he hr
  intro q m d hh hd hδ A J
  obtain ⟨C,hC,h⟩ := he q m d hh hδ A J
  obtain ⟨T,ht⟩ := hr q
  refine ⟨C,hC,?_⟩
  intro b hβ h₁ s
  filter_upwards [h b hβ h₁ s,eventually_ge_atTop T,eventually_ge_atTop (256:ℝ),
    Shield.fits q.setup m.width.B] with N hN hT hn hf
  intro p hpoint
  obtain ⟨hm,hx,hG⟩ := hpoint
  have hl := p.size.length
  have h₀ := (ht N hT p.i hl.ge (by linarith only [hn,hl]) p.size.strength).1
  have hfit := hf p.i hl.ge
  have hp : Principal p.kinetic := by
    apply recorded_principal
    intro i j
    exact (hG i j).trans (one_div_le_one_div_of_le (by norm_num)
      (Real.le_sqrt_of_sq_le (by linarith only [hn,hl])))
  refine ⟨h₀,h₀.grid_exists,?_⟩
  intro r hcap
  let x := p.i.y*Real.sqrt p.G.det/p.i.length - 1
  have hh' := m.below_supply Wn φ q p r h₀ hfit hp hd x (A*p.i.variance)
    (Nat.le_succ _) hcap
  exact hN _ rfl ⟨N,p,r,h₀,hfit,hp,hd,hm,hx,hG,rfl⟩ hh'

/-- The selected finite family and method exist for every large clipping level. -/
theorem constructed_blocklem (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L : ℝ) (hl : 0 ≤ L)
    (hβ : 0 < β) (hu : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      β ≤ 10*q.δ ∧ q.δ ≤ β ∧ m.ReadyBasis φ (L+1) B ∧
      ∀ A J : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, β < b → b ≤ 1 →
      ∀ s : ℕ, ∀ᶠ N in atTop, PointBlocks Wn φ m B A J C b N L s := by
  filter_upwards [point_blocklem Wn φ L hl hu] with B he
  obtain ⟨q,m,hd,hδ,_,_,_,_,_,hh,_,hb,_,⟨d⟩,_⟩ :=
    Method.common_basis φ L B (fun _ : Fin 1 => pulse φ) (Density.normalize φ)
      (g := β) (M := 24) (K := 1) (C := 1) (H := 104)
      hβ hu hβ (by linarith) le_rfl zero_lt_one zero_lt_one (by norm_num)
  exact ⟨q,m,hd,hδ,hb,he q m d (by linarith only [hh]) hd hδ⟩

#print axioms constructed_blocklem
end Critical.Shield.Spatial
