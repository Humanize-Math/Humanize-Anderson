import Critical.AlarmPatchInput
import Critical.AlarmHeatTests

/-! Real test functions at both ends of the heat-smoothed field.
No variance approximation on their linear combinations is assumed. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass Filter Function MeasureTheory PAM4D Set Seed
open scoped BigOperators ENNReal NNReal InnerProductSpace FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {b : ℕ → Visit μ valid} {M J : ℝ}

namespace Visit

def radius (a : Visit μ valid) := Real.sqrt a.time

theorem radius_pos (a : Visit μ valid) : 0 < a.radius := Real.sqrt_pos.mpr (a.p.r.pos _)

theorem width (a : Visit μ valid) (h : a.p.i.length ≤ 2*a.p.N) :
    a.radius ≤ Real.exp (-(β/2*a.p.i.length)) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨(Real.exp_pos _).le,?_⟩
  rw [sq,← Real.exp_add]
  exact (a.p.r.last _ a.inside).trans
    (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left h s.beta.le]))

theorem period (hl : Tendsto (length b) atTop atTop)
    (hn : ∀ n, (b n).p.i.length ≤ 2*(b n).p.N) :
    Tendsto (fun n => 1/(b n).radius) atTop atTop := by
  have hh := Real.tendsto_exp_atTop.comp
    (hl.const_mul_atTop (show 0 < β/2 by exact half_pos s.beta))
  exact tendsto_atTop_mono (fun n => by
    change Real.exp (β / 2 * (b n).p.i.length) ≤ 1/(b n).radius
    rw [one_div,le_inv_comm₀ (Real.exp_pos _) (b n).radius_pos,← Real.exp_neg]
    exact (b n).width (hn n)) hh

end Visit

variable [IsProbabilityMeasure μ]

structure ProjectionCut (b : ℕ → Visit μ valid) (M J : ℝ) extends Faults b M where
  step : ∀ n, (b n).Retained
  U : ℕ → ℝ
  pos : ∀ n, 0 ≤ U n
  uniform : ∀ n z, ‖((b n).p.pre (step n).k).V z‖ ≤ U n
  high : ∀ n, (b n).p.i.length ≤ 2*(b n).p.N
  t : ℕ → ℝ
  ht : ∀ n, 0 < t n
  kernel : ∀ n, Kernel μ (step n).effective (ht n)
  P : ℕ
  H : ℝ
  Hpos : 0 ≤ H
  mass : Tendsto (fun n => length b n *
    ProbabilityTheory.variance (Kernel.constant (step n).effective) μ) atTop (𝓝 (variance M))
  weighted : ∀ᶠ n in atTop, (kernel n).weight (length b n^(-20:ℝ)*(b n).radius) ≤
    H*(1+Real.log (length b n))^P*length b n^(-1:ℝ)
  φ : UnitTorusMollifier
  C : ℝ
  Cpos : 0 ≤ C
  patches : ∀ᶠ n in atTop, let ρ := length b n^(-20:ℝ)*(b n).radius;
    ∀ ψ, ∃ R : ℝ, 0 ≤ R ∧ R ≤ C*length b n*ρ ∧
      Nonempty (Patches μ (step n).effective (ht n) ψ ρ R (C*ρ^2*length b n^4)
        (C*ρ^2*length b n^(-60:ℝ)))
  f : ℕ → Endpoint
  g : ℕ → Endpoint
  limits : Limits b (fun j => Endpoint.target (f j) (g j))
    (fun n z j => (step n).centered ((b n).vector (ht n) ((f j).window (b n).radius_pos n))
      ((b n).vector (ht n) ((g j).window (b n).radius_pos n)) z) bad J

def ProjectionCut.tests (x : ProjectionCut b M J) (hl : Tendsto (length b) atTop atTop) :
    CutTests b M J where
  toFaults := x.toFaults
  f j := Endpoint.target (x.f j) (x.g j)
  step := x.step
  U := x.U
  pos := x.pos
  uniform := x.uniform
  t := x.t
  ht := x.ht
  left n j := (x.f j).window (b n).radius_pos n
  right n j := (x.g j).window (b n).radius_pos n
  limits := x.limits
  estimates := by
    intro T q
    have hh := Visit.period hl x.high
    obtain ⟨hd,B,hB,h⟩ := Endpoint.control x.f x.g (fun n => (b n).radius_pos) T q hh
    refine ⟨⟨x.t,x.ht,x.kernel,fun n => (b n).radius,fun n => (b n).radius_pos,x.P,
      B,x.H,⟨hB,x.Hpos⟩,x.mass,hd,h.mono (fun _ hu => hu.2.2),x.weighted⟩,rfl,
      ⟨⟨x.φ,x.C,B,⟨x.Cpos,hB⟩,?_,h.mono (fun _ hu => hu.2.1),h.mono (fun _ hu => hu.1),?_⟩⟩⟩
    · exact (hh.eventually_ge_atTop (1:ℝ)).mono fun n hn =>
        (one_le_div (b n).radius_pos).mp hn
    · exact x.patches.mono fun _ hn => hn _

def ProjectionCut.blocks (x : ProjectionCut b M J) (hl : Tendsto (length b) atTop atTop) :
    BlockData b M J := (x.tests hl).blocks hl

end Critical.Shield.Alarm

