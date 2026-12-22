import Critical.AlarmAlignLaw
import Critical.AlarmMountBody

/-! The final fixed-reference readout is the physical, unscaled
measurement in the path comparisons. The same schedule and grid
are used throughout the identity. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmAlignMeasureInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}



def mark (x : State) : ℝ := s.read x (s.sample x).r.k (-β*N)

theorem final_face (x : State) : Face (s.sample x) (-β*N) (s.sample x).r.k :=
  ⟨le_rfl,by rw [← s.terminal x]; exact (s.sample x).r.arc_left _⟩

private theorem normalize {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    (a : Contact Z β) {c : ℝ} (e : Readout.Schedule c) (j : ℕ) {y : ℝ}
    (ht : a.S = (e.d j)^2)
    (hy : (∫ z, (⟪zeroMode,a.fixedG z zeroMode⟫_ℂ).re ∂μ) = y) :
    a.physicalMean μ = ((e.data j).K⁻¹)^2 * (y - (e.data j).K) := by
  have hb : a.base = (e.data j).K := by rw [a.base_eq,e.K_formula,ht]
  change ((∫ z, (⟪zeroMode,a.fixedG z zeroMode⟫_ℂ).re ∂μ) - a.base) / a.base^2 = _
  rw [hb,hy,inv_pow,div_eq_mul_inv,mul_comm]

private theorem physical_raw (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    {L : ℝ} (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
    (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
    {c : ℝ} (e : Readout.Schedule c) (j : ℕ)
    (u : SectionAt r) (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B)
    (hp : Principal p.kinetic) (hd : β ≤ 10*q.δ)
    (hG : matrixCube p.G (β/256)) (hk : u.k = r.k)
    (he : RealAxis.HeatSymbol.time u.s = (e.d j)^2) :
    (m.physicalContact W φ q p r h u ht hp hd).physicalMean (Seed.product P : Measure (ℕ → Ω))
      = ((e.data j).K⁻¹)^2 *
        (m.rawMean W φ p.i r B p.c p.kinetic (Readout.reference p)
          h.good.2.1.1 e j - (e.data j).K) :=
  normalize (μ := (Seed.product P : Measure (ℕ → Ω))) (m.physicalContact W φ q p r h u ht hp hd)
    e j he (m.rawMean_ident W φ q p r h e j u ht hp hd hG hk he)

private theorem final_index (x : State) :
    (s.sample x).r.k = (s.mesh x).k := rfl

private theorem read_raw {c : ℝ} (e : Readout.Schedule c) {i : ℕ} {t : ℝ}
    (hi : Face (s.sample x) t i) (hp : Principal (record s.pos x).kinetic)
    (hG : matrixCube (record s.pos x).G (β/256)) (hk : i = (s.mesh x).k)
    (he : RealAxis.HeatSymbol.time (-t) = (e.d j)^2) :
    let p := record s.pos x
    s.read x i t = ((e.data j).K⁻¹)^2 *
      (m.rawMean W φ p.i (s.mesh x) B p.c p.kinetic (Readout.reference p)
        (s.start x).good.2.1.1 e j - (e.data j).K) :=
  (s.read_eq hi hp).trans
    (physical_raw W φ m (record s.pos x) (s.mesh x) (s.start x) e j
      ((s.mesh x).onArc hi.bound hi.inside) (s.fits_at x) hp s.step hG hk he)

theorem mark_raw {c : ℝ} (e : Readout.Schedule c) (hN : 1/Real.sqrt N ≤ β/256)
    (hx : Trajectory.Body.Safe β J N x) (hj : β*N = e.β*scale j) :
    let p := record s.pos x
    s.mark x = ((e.data j).K⁻¹)^2 *
      (m.rawMean W φ p.i (s.mesh x) B p.c p.kinetic (Readout.reference p)
        (s.start x).good.2.1.1 e j - (e.data j).K) := by
  intro p
  have hp := Trajectory.Body.principal s.pos x hx s.large
  have hG : matrixCube p.G (β/256) := by
    rw [show p.G = G x from (values s.pos x hx.toInside).2.2]
    exact Trajectory.Body.cube x (hx.small.trans hN)
  have he : RealAxis.HeatSymbol.time (-(-β*N)) = (e.d j)^2 := by
    rw [RealAxis.HeatSymbol.time,neg_neg,neg_mul,hj,Readout.Schedule.d,neg_mul]
  exact s.read_raw e (s.final_face x) hp hG (s.final_index x) he

end Gauge
end Critical.Shield.Method.Vary
