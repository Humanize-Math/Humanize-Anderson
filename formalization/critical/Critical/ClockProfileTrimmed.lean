import Critical.ClockProfileAxes

/-! A three-contraction gauge has no endpoint shift hypothesis. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance profileTrimmedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath

variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
variable {s : Gauge W φ m B L} {x : State} {e : TwoLoop.Endpoint}
open TwoLoop.Return
namespace Gauge

open Outer
open Trajectory (probeValue OperatorReading)
local notation "π₀" => (Seed.product P : Measure (ℕ → Ω))

variable {δ : ℝ} {rates : Contact.Rates} {tail : TailRange}


open TwoLoop.Physical


structure Trimmed (s : Gauge W φ m B L) (x : State) (K N δ : ℝ) where
  visit : Visit (supply P) (fun _ : Course (Space Ω) m => True)
  source : visit.p = s.sample x
  retained : visit.Retained
  C : ℝ
  D : ℝ
  data : Trim retained (Trajectory.Body.G x) (1/(16*Real.pi^2)) C D N K δ
  contract : data.Contracts
  slow : data.ω ≤ 1
  begin_lo : Real.log N/200 ≤ data.time 0 + L
  begin_hi : data.time 0 + L ≤ Real.log N/32

namespace Trimmed
variable (p : s.Trimmed x K N δ)

def finish := p.data.time p.data.n

def finalValue :=
  Real.sqrt (Trajectory.Body.G x+TwoLoop.Physical.shift p.retained
    (p.data.index p.data.n) p.finish).det /
      (d₀*p.retained.profile (p.data.index p.data.n) p.finish)

def Aligned (y : ℝ) (rates : Contact.Rates) : Prop :=
  p.visit.p.r.logPoint (p.visit.j+1) ≤ y ∧
  256 ≤ p.C ∧ 2*(|rates.L| *(2*Real.pi)^2) ≤ p.C


def beginTime := p.data.time 0

theorem onArc (j : ℕ) : p.data.time j ∈ p.visit.p.r.arc (p.data.index j) :=
  scan_arc ((p.data.prior j).trans p.retained.prior)
    (retained_arc p.retained (p.data.prior j) (p.data.low j))

theorem face : Face (s.sample x) p.beginTime (p.data.index 0) := by
  rw [← p.source]
  exact ⟨((p.data.prior 0).trans p.retained.prior).trans p.visit.inside.le,p.onArc 0⟩

theorem ufield (hx : Trajectory.Body.Safe β J L x) :
    courseField (s.sample x) (p.data.index 0) p.beginTime =
      p.retained.field (p.data.index 0) p.beginTime := by
  have ho : p.visit.p.Origin W φ (2+1) B := by rw [p.source]; exact (s.valid hx).origin
  rw [← p.source]
  exact retained_field ho p.retained (p.data.prior 0) (p.data.low 0)

open scoped ComplexConjugate

theorem first_mean (hx : Trajectory.Body.Safe β J L x) (k : Grid 4) :
    TwoLoop.Physical.M p.retained (p.data.index 0) k p.beginTime =
      (∫ z, probeValue (s.firstOperator hx p.face).field k z ∂π₀).re := by
  let e := torusOperatorMode 1 k
  let b := s.firstOperator hx p.face
  let H := fun A : UnitTorusOperator => (⟪e,A e⟫_ℂ).re
  have hh (z : ℕ → Ω) : probeValue b.field k z = (H (b.field z) : ℂ) := by
    have hc : conj ⟪e,b.field z e⟫_ℂ = ⟪e,b.field z e⟫_ℂ := by
      rw [inner_conj_symm,b.field_symmetric]
    have hi := congrArg Complex.im hc
    rw [Complex.conj_im] at hi
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im]
      exact show (⟪e,b.field z e⟫_ℂ).im = 0 by linarith
  have hw := (m.field_ident W φ q (record s.pos x) (s.mesh x) (s.start x)
    (s.fits_at x) (Trajectory.Body.principal s.pos x hx s.large) s.step
    ((s.mesh x).onArc p.face.bound p.face.inside) (s.sample x).x H
    (by intro I _ U hm; exact Complex.continuous_re.measurable.comp
          ((innerSL ℂ e).measurable.comp (hm e)))).integral_eq
  simp only [Mesh.onArc,neg_neg] at hw
  change (∫ z, H (b.field z) ∂π₀) =
    ∫ z, H (courseField (s.sample x) (p.data.index 0) p.beginTime z) ∂supply P at hw
  rw [p.ufield hx] at hw
  change _ = (∫ z, probeValue b.field k z ∂π₀).re
  simp_rw [hh]
  rw [integral_complex_ofReal,Complex.ofReal_re,hw]
  rfl

theorem first_matrix (hx : Trajectory.Body.Safe β J L x) :
    TwoLoop.Physical.matrix (fun k => TwoLoop.Physical.M p.retained (p.data.index 0) k p.beginTime) =
      measuredMatrix (Seed.product P) (probeValue (s.firstOperator hx p.face).field) := by
  simp_rw [p.first_mean hx]
  rfl

theorem windows :
    Window N (Real.exp (p.beginTime+L)) ∧ (Real.exp (p.beginTime+L)^2)^2 ≤ N^(1/8:ℝ) := by
  have hn := p.data.unit.trans p.data.large
  have hp := zero_lt_one.trans_le hn
  have hz := Real.log_nonneg hn
  have hl := p.begin_lo
  have hu := p.begin_hi
  change Real.log N/200 ≤ p.beginTime+L at hl
  change p.beginTime+L ≤ Real.log N/32 at hu
  refine ⟨⟨Real.one_le_exp_iff.mpr (by linarith only [hl,hz]),?_,?_⟩,?_⟩
  · rw [Real.rpow_def_of_pos hp,← Real.exp_nat_mul,Real.exp_le_exp]
    norm_num
    linarith only [hl]
  · rw [← Real.exp_nat_mul,← Real.log_le_log_iff (Real.exp_pos _) hp,Real.log_exp]
    norm_num
    linarith only [hu,hz]
  · rw [Real.rpow_def_of_pos hp,← pow_mul,← Real.exp_nat_mul,Real.exp_le_exp]
    norm_num
    linarith only [hu]


theorem trace_bound (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) (hj : 0 ≤ J) :
    ∀ᶠ N in atTop, ∀ {K L R A δ y : ℝ} {s : Gauge W φ m B L} {x : State}
      (p : s.Trimmed x K N δ), Trajectory.Body.Safe β J L x → N ≤ L →
      Inward (s.sample x) P R A → Through (s.sample x) P y R →
      p.visit.p.r.logPoint (p.visit.j+1) ≤ y →
      |(shift p.retained (p.data.index 0) (p.data.time 0)).trace| ≤ 512/N := by
  filter_upwards [first_trace W φ m B J hj] with N he
  intro K L R A δ y s x p hx hl hi hv hy
  have ht := (p.onArc 0).2.trans ((p.visit.p.r.logPoint_mono
    (Nat.succ_le_succ ((p.data.prior 0).trans p.retained.prior))).trans hy)
  have hh := he hx p.face hl hi hv ht p.windows.1 p.windows.2
  rw [← p.first_matrix hx] at hh
  exact hh

end Trimmed
end Gauge
end Critical.Shield.Method.Vary
