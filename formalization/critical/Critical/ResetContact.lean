import Critical.ResetVariational
import Critical.RollingThrough
import Critical.RollingFlow

/-! Effective scalar tests can be integrated using only the gap,
the microscopic potential bound and the heat symbol at frequency zero. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

structure Solution (a : Course (Space Ω) m) (i : ℕ) (t : ℝ)
    (y : Contact (Space Ω) β) : Prop where
  symbol : y.a = a.a
  phase : y.b = a.pre i
  time : -y.s = t
  short : y.S ≤ 1
  unit : y.a.ω 0 = 1
  potential : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, ‖y.b.V z‖ ≤ K

variable {y : Contact (Space Ω) β} {t : ℝ}

theorem Solution.response (h : Solution a i t y) (z : Space Ω) :
    ‖y.response z‖ ≤ 2/β := by
  have ht := y.positive
  have he : Real.exp (-y.S) ≤ 1/(y.S+1) := by
    rw [Real.exp_neg,one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr (Real.add_one_le_exp _)
  have hc : y.S ≤ 2*y.base := by
    rw [y.base_eq]
    have hu : 1/(y.S+1) ≤ 1-y.S/2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_of_le_one_right ht.le h.short]
    linarith only [he,hu]
  rw [Contact.response,norm_smul,Complex.norm_real,Real.norm_of_nonneg
    (inv_nonneg.mpr y.base_pos.le)]
  refine (mul_le_mul_of_nonneg_left ((y.G z).le_opNorm _)
    (inv_nonneg.mpr y.base_pos.le)).trans ?_
  rw [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one,
    inv_mul_le_iff₀ y.base_pos,← mul_div_assoc,mul_comm _ (2:ℝ)]
  exact (y.solve z).choose_spec.2.trans (div_le_div_of_nonneg_right hc y.pos.le)

theorem Solution.integrable (h : Solution a i t y) (P : ProbabilityMeasure Ω) :
    Integrable (Alarm.Kernel.constant y.field) (supply P) := by
  obtain ⟨D,hd,hu⟩ := h.potential
  have hi : Integrable (arcEntry y.a y.b (-y.s)) (supply P) := by
    refine .mono' (integrable_const (‖e₀‖*((D+D*(y.S/β)*D)*‖e₀‖))) y.arc_meas.aestronglyMeasurable
      (.of_forall fun z => y.arc_bound hd le_rfl z (hu z))
  refine hi.re.congr (.of_forall fun z => ?_)
  change (⟪e₀,arcPotential y.a y.b (-y.s) z e₀⟫_ℂ).re = _
  rw [y.arc_field]
  rfl

theorem Solution.scalar (h : Solution a i t y) (P : ProbabilityMeasure Ω) :
    heightAt a P i t = radiusTime t * ∫ z, Alarm.Kernel.constant y.field z ∂supply P := by
  have he : courseField a i t = y.field := by
    rw [courseField,← h.symbol,← h.phase,← h.time]
    exact funext y.arc_field
  rw [heightAt,he]

theorem Solution.radius (h : Solution a i t y) : radiusTime t ≤ 1 := by
  rw [← h.time]
  exact h.short

theorem rolling_solution (s : Gauge W φ m B N) (hx : Trajectory.Body.Safe β J M x)
    (hl : N ≤ M) (hu : M ≤ (⌊N⌋₊:ℝ)+1) (hj : j ≤ s.grid.k) (he : t ∈ s.grid.arc j) :
    ∃ y : Contact (Space Ω) β, Solution (s.rolling M x) j t y := by
  obtain ⟨y,ha,hb,hs⟩ := s.rolling_contact hx hl hu hj he
  refine ⟨y,ha,hb,hs,?_,?_,q.setup.potential/s.startTime,
    div_nonneg q.setup.bound s.startTime_pos.le,?_⟩
  · have hh := (s.grid.onArc hj he).short
    rw [Contact.S,show y.s = -t by linarith only [hs]]
    exact hh.trans (Real.exp_le_one_iff.mpr (by nlinarith only [mul_pos q.beta s.pos]))
  · exact y.zero_frequency (hG := matrixCube_of_upper
      (s.rollingPoint M x).symm (s.rollingPoint M x).cube) ha
  intro z
  rw [hb]
  exact s.rolling_bound hx hl hu hj z

theorem actual_solution (s : Gauge W φ m B M) (hx : Trajectory.Body.Safe β J M x)
    (hj : j ≤ s.grid.k) (he : t ∈ s.grid.arc j) :
    ∃ y : Contact (Space Ω) β, Solution (s.sample x) j t y := by
  obtain ⟨y,h⟩ := rolling_solution s hx le_rfl (Nat.lt_floor_add_one M).le hj he
  have e := s.rolling_sync s x le_rfl rfl
  exact ⟨y,h.symbol.trans e.symbol,h.phase.trans (e.phase _ (fun _ _ => rfl)),h.time,
    h.short,h.unit,h.potential⟩

end Critical.Shield.Reset
