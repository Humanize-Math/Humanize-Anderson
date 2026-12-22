import Critical.MeterAverage
import Critical.MeterSquare

/-! A common second moment bound for perturbations in all parameters. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 830000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

namespace Gauge
variable (s : Gauge W φ m B A)
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem start_square :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w u : Input} (h : s.Room w) (g : s.Room u),
    ∃ D : (ℕ → Ω) → ℝ, Integrable (fun z => D z ^ 2) ν₀ ∧ (∫ z, D z ^ 2 ∂ν₀) ≤ C*dist w u ^ 2 ∧
      ∀ z, dist w u ≤ D z ∧ ‖h.source.V (restore W z) - g.source.V (restore W z)‖ ≤ D z := by
  obtain ⟨K,hK,hs⟩ :=
    RollingNoise.field_square φ (Real.exp_pos (-(A+2))) (Seed.copy W 0)
  let a := Real.pi / Real.sqrt (A+2)
  let T := B*Real.exp (2*(A+2))
  have hb := (s.start 0).hb
  have hn := s.pos
  have ha : 0 < a := by unfold a; positivity
  have ht : 0 ≤ T := by unfold T; positivity
  let L := T/a+2*T+1
  have hl : 1 ≤ L := le_add_of_nonneg_left (by positivity)
  have hl₀ := zero_le_one.trans hl
  refine ⟨2*L^2+128*K,by positivity,?_⟩
  intro w u h g
  let X (z : ℕ → Ω) := ‖φ.sample (Seed.copy W 0) h.data.i.ε z -
    φ.sample (Seed.copy W 0) g.data.i.ε z‖
  have hx : Integrable (fun z => X z ^ 2) ν₀ ∧
      (∫ z, X z ^ 2 ∂ν₀) ≤ K * dist h.indexScale g.indexScale ^ 2 :=
    hs h.indexScale g.indexScale
  let D (z : ℕ → Ω) := L * dist w u + 8 * X z
  have hh (z) : D z ^ 2 ≤ 2*L^2 * dist w u ^ 2 + 128 * X z ^ 2 := by
    unfold D
    nlinarith only [sq_nonneg (L * dist w u - 8 * X z)]
  have hi := (integrable_const (μ := ν₀) (2*L^2 * dist w u ^ 2)).add (hx.1.const_mul 128)
  have hy : Integrable (fun z => D z ^ 2) ν₀ := by
    refine hi.mono' ?_ (.of_forall fun z => ?_)
    · have hX : Measurable X :=
        ((φ.measurable_sample (Seed.copy W 0) h.data.i.ε).sub
          (φ.measurable_sample (Seed.copy W 0) g.data.i.ε)).norm
      exact ((measurable_const.add (measurable_const.mul hX)).pow_const _).aestronglyMeasurable
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hh z
  refine ⟨D,hy,(integral_mono hy hi hh).trans ?_,?_⟩
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const (2*L^2 * dist w u ^ 2)) (hx.1.const_mul 128),
      integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul,integral_const_mul,
      add_mul (2*L^2) (128*K),mul_assoc 128 K]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hx.2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (h.scale_dist g) 2) hK))
      (by norm_num))
  intro z
  have hp : 0 ≤ X z := norm_nonneg _
  refine ⟨(le_mul_of_one_le_left dist_nonneg hl).trans (le_add_of_nonneg_right
    (by positivity : 0 ≤ 8*X z)),?_⟩
  have hm := VaryMatrix.initial_motion W φ h.data.kinetic g.data.kinetic h.data.c g.data.c
    hb.le ha (i := h.data.i) (j := g.data.i) h.coupling_min g.coupling_min z hp
    (fun x => by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans
        ((φ.sample (Seed.copy W 0) h.data.i.ε z -
          φ.sample (Seed.copy W 0) g.data.i.ε z).norm_coe_le_norm x))
  have h₁ := mul_le_mul (div_le_div_of_nonneg_right h.maximum ha.le)
    (h.coupling_dist g) (abs_nonneg _) (div_nonneg ht ha.le)
  have h₂ := add_le_add (h.threshold_dist g) (mul_le_mul_of_nonneg_right g.coupling_max hp)
  exact (hm.trans (add_le_add (add_le_add h₁ h₂) (h.mass_dist g))).trans_eq
    (by unfold D L T; rw [add_mul,add_mul,one_mul]; abel)

theorem response_square (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w u : Input} (h : s.Room w) (g : s.Room u),
    ∃ D : (ℕ → Ω) → ℝ, Integrable (fun z => D z ^ 2) ν₀ ∧ (∫ z, D z ^ 2 ∂ν₀) ≤ C*dist w u ^ 2 ∧
      ∀ z, ‖(h.contact hj hy).fixedG z - (g.contact hj hy).fixedG z‖ ≤ D z := by
  obtain ⟨K,hK,hs⟩ := s.start_square
  let M := q.setup.potential/s.startTime
  have hm : 0 ≤ M := div_nonneg q.setup.bound s.startTime_pos.le
  let T := RealAxis.HeatSymbol.time (-y)/(β/2)
  have ht : 0 ≤ T := div_nonneg (RealAxis.HeatSymbol.time_pos _).le (half_pos q.beta).le
  obtain ⟨C,hC,hc⟩ := m.phase_change W s.grid s.rolling_good.2.1.1 j hm
  let L := T*(8*(1+M*T)+T)*C
  have hl : 0 ≤ L := by
    have := zero_le_one.trans hC
    unfold L
    positivity
  refine ⟨L^2*K,mul_nonneg (sq_nonneg _) hK,?_⟩
  intro w u h g
  obtain ⟨D,hi,hd,hv⟩ := hs h g
  refine ⟨fun z => L*D z,?_,?_,?_⟩
  · simp only [mul_pow]
    exact hi.const_mul (L^2)
  · simp only [mul_pow]
    rw [integral_const_mul,mul_assoc (L^2) K]
    exact mul_le_mul_of_nonneg_left hd (sq_nonneg _)
  intro z
  have h₀ := dist_nonneg.trans (hv z).1
  have h₁ (i k) := (h.matrix_dist g i k).trans (hv z).1
  have h₂ : ‖(h.stage j).V (restore W z) - (g.stage j).V (restore W z)‖ ≤ C*D z :=
    hc (restore W z) h.cube g.cube h.source g.source rfl rfl
      (h.stages hj _) (g.stages hj _) h₀ h₁ (hv z).2
  have ha := (h.contact hj hy).fixed_spec h.near q.short z
  have hb := (g.contact hj hy).fixed_spec g.near q.short z
  change _ ≤ L*D z
  unfold L
  rw [mul_assoc _ C]
  exact VaryMatrix.inverse_compare (d := h.stage j) (e := g.stage j)
    (a := Screen.iso) (b := Screen.iso) (s := -y)
    h.cube g.cube (h.kinetic_stage j) (g.kinetic_stage j)
    (mul_nonneg (zero_le_one.trans hC) h₀)
    (fun i k => (h₁ i k).trans (le_mul_of_one_le_left h₀ hC)) h₂ (g.bounded hj _)
    (.inl rfl) ha.1 hb.1 ha.2 hb.2

end Gauge
end Critical.Shield.Method.Vary
