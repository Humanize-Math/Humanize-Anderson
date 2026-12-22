import Critical.TransitPointTransfer
import Critical.TransitPointFatou
import Critical.PivotIntegrable

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPointJetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


open Tangent
variable {X : ℝ} {u : Input} {j : ℕ}

theorem secant_bound (ha : s.Account X) (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j ≤ s.grid.k) :
    ∀ᶠ u in 𝓝 w, Integrable (fun z => ‖s.potentialAt j u z - s.potentialAt j w z‖^2) ν₀ ∧
      (∫ z, ‖s.potentialAt j u z - s.potentialAt j w z‖^2 ∂ν₀) ≤
        (Real.exp (historyExponent m*A)^2*X^14) * dist u w^2 := by
  obtain ⟨R,hr,hr',he⟩ := scale_window hw.self_of_nhds
  filter_upwards [hw,he] with u hu hf
  let g := hw.self_of_nhds
  obtain ⟨hi,hc⟩ := charge_second ha hu g hr hr' (hf hu) (he.self_of_nhds g)
  have hh (z) : ‖s.potentialAt j u z - s.potentialAt j w z‖^2 ≤
      Real.exp (historyExponent m*A)^2 * charge X hu g z^2 := by
    rw [hu.potential,g.potential,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (history_exp hu g z hj
      (covers_matrix ha hu g z) (covers_field ha hu g z)) _
  have ht := hi.const_mul (Real.exp (historyExponent m*A)^2)
  have hx : Integrable (fun z => ‖s.potentialAt j u z - s.potentialAt j w z‖^2) ν₀ := by
    refine ht.mono' ?_ (.of_forall fun z => (Real.norm_of_nonneg (sq_nonneg _)).le.trans (hh z))
    exact ((((s.potential_meas j u).sub (s.potential_meas j w)).norm.measurable).pow_const
        2).aestronglyMeasurable
  refine ⟨hx,(integral_mono hx ht hh).trans ?_⟩
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)

theorem jet_crude (ha : s.Account X) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hj : j ≤ s.grid.k) {v : Input} (hv : ‖v‖ ≤ Real.exp (8*A)) :
    Cost ((ν₀).restrict (h.safe j)) (fun z => ‖h.jet v s.surface j z‖^2)
      (Real.exp ((historyExponent m+22)*A)) := by
  have he : StrictLimits ((ν₀).restrict (h.safe j)) (s.potentialAt j) w
      (fun v => h.jet v s.surface j) :=
    fun d => path_differential d hw s.surface_coupled hj
      ((ae_restrict_mem (h.safe_meas hj)).mono fun _ hz => h.safe_good hz)
  refine ⟨h.jet_square hw hj v,(he.second_bound (secant_bound ha hw hj) v).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2)
    (by positivity)).trans_eq (by
      rw [ha.ambient,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul,
        ← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
      push_cast
      ring_nf)

end Gauge.Shot
end Critical.Shield.Method.Vary
