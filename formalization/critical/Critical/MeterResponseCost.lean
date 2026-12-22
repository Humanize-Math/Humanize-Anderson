import Critical.MeterInitialCost
import Critical.MeterWidth

/-! A bound on the actual random observations. The factor involving
the number of insertions occurs only once, after the initial data. -/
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
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

namespace Shot
variable {X : ℝ} (p : s.Account X) (b : s.Shot y) (h : s.Room w) (g : s.Room u)

include p

private theorem inverse_raw (z : ℕ → Ω) :
    let T := RealAxis.HeatSymbol.time (-y)/(β/2)
    ‖(h.contact b.bound b.arc).fixedG z - (g.contact b.bound b.arc).fixedG z‖ ≤
      T*(8*(1+q.setup.potential/s.startTime*T)+T)*
        (Real.exp (historyExponent m*A) * charge X h g z) := by
  let F := Real.exp (historyExponent m*A) * charge X h g z
  have hc := covers_dist p h g z
  have hf : charge X h g z ≤ F := le_mul_of_one_le_left (dist_nonneg.trans hc)
    (Real.one_le_exp_iff.mpr (mul_nonneg (historyExponent_nonneg m) s.pos.le))
  have h₀ := (dist_nonneg.trans hc).trans hf
  let j := s.grid.firstFace y
  have h₁ : ∀ i k, |h.data.G i k - g.data.G i k| ≤ F :=
    fun i k => (h.matrix_dist g i k).trans (hc.trans hf)
  have h₂ : ‖(h.stage j).V (restore W z) - (g.stage j).V (restore W z)‖ ≤ F :=
    history_exp h g z b.bound (covers_matrix p h g z) (covers_field p h g z)
  have ha := (h.contact b.bound b.arc).fixed_spec h.near q.short z
  have hb := (g.contact b.bound b.arc).fixed_spec g.near q.short z
  exact VaryMatrix.inverse_compare (d := h.stage j) (e := g.stage j)
    (a := Screen.iso) (b := Screen.iso) (s := -y)
    h.cube g.cube (h.kinetic_stage j) (g.kinetic_stage j) h₀ h₁ h₂ (g.bounded b.bound _)
    (.inl rfl) ha.1 hb.1 ha.2 hb.2

theorem path_cost (z : ℕ → Ω) :
    |b.sample w z - b.sample u z| ≤ (X^16 * Real.exp (historyExponent m*A)) * charge X h g z := by
  let F := Real.exp (historyExponent m*A) * charge X h g z
  have h₀ : 0 ≤ F := mul_nonneg (Real.exp_pos _).le (dist_nonneg.trans (covers_dist p h g z))
  have hp := p.pos
  have hv := inverse_raw p b h g z
  have hu := hv.trans (mul_le_mul_of_nonneg_right (resolver_cost p b) h₀)
  exact (b.delta h g hu).trans ((mul_le_mul_of_nonneg_right (score_cost p b)
    (by positivity : 0 ≤ X^7*F)).trans_eq (by unfold F; ring))

theorem square_cost (hr : 0 < R) (hr' : R ≤ 1) (hu : RollingNoise.Box.Fits R h.indexScale)
    (hv : RollingNoise.Box.Fits R g.indexScale) :
    Integrable (fun z => (b.sample w z-b.sample u z)^2) ν₀ ∧
      (∫ z, (b.sample w z-b.sample u z)^2 ∂ν₀) ≤
        X^46 * Real.exp (historyExponent m*A)^2 * dist w u^2 := by
  obtain ⟨hi,hd⟩ := charge_second p h g hr hr' hu hv
  let L := X^16 * Real.exp (historyExponent m*A)
  have hb (z : ℕ → Ω) : (b.sample w z - b.sample u z)^2 ≤ L^2*charge X h g z^2 := by
    rw [← mul_pow,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (path_cost p b h g z) _
  have hx : Integrable (fun z => (b.sample w z - b.sample u z)^2) ν₀ := by
    refine (hi.const_mul (L^2)).mono' ?_ (.of_forall fun z => ?_)
    · exact (((b.finite w).aemeasurable.sub (b.finite u).aemeasurable).pow_const _).aestronglyMeasurable
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hb z
  refine ⟨hx,(integral_mono hx (hi.const_mul (L^2)) hb).trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans_eq (by unfold L; ring)

end Shot
end Gauge
end Critical.Shield.Method.Vary
