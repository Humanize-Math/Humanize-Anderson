import Critical.TransitHeatRareEntry

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatRareJetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {X t : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ] {j : ℕ}

theorem secant_rare (ha : s.Account X) (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j ≤ s.grid.k)
    (hF : RareFields W φ X) (hμ : μ ≤ ν₀)
    (ht : 1 ≤ t) (hm : μ univ ≤ ENNReal.ofReal (Real.exp (-2*t))) :
    ∀ᶠ u in 𝓝 w, Integrable (fun z => ‖s.potentialAt j u z - s.potentialAt j w z‖^2) μ ∧
      (∫ z, ‖s.potentialAt j u z - s.potentialAt j w z‖^2 ∂μ) ≤
        (Real.exp (historyExponent m*A)^2*X^14*Real.exp (-t)) * dist u w^2 := by
  obtain ⟨R,hr,hr',he⟩ := scale_window hw.self_of_nhds
  filter_upwards [hw,he] with u hu hf
  let g := hw.self_of_nhds
  obtain ⟨hi,hc⟩ := charge_rare ha hu g hF hμ ht hm hr hr' (hf hu) (he.self_of_nhds g)
  have hh (z) : ‖s.potentialAt j u z - s.potentialAt j w z‖^2 ≤
      Real.exp (historyExponent m*A)^2 * charge X hu g z^2 := by
    rw [hu.potential,g.potential,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (history_exp hu g z hj
      (covers_matrix ha hu g z) (covers_field ha hu g z)) _
  have ht := hi.const_mul (Real.exp (historyExponent m*A)^2)
  have hx : Integrable (fun z => ‖s.potentialAt j u z - s.potentialAt j w z‖^2) μ := by
    refine ht.mono' ?_ (.of_forall fun z => (Real.norm_of_nonneg (sq_nonneg _)).le.trans (hh z))
    exact ((((s.potential_meas j u).sub (s.potential_meas j w)).norm.measurable).pow_const
        2).aestronglyMeasurable
  refine ⟨hx,(integral_mono hx ht hh).trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans_eq (by ring)

def scatterPrice (m : Method q.setup) : ℝ :=
  4*(historyExponent m + |crudePrice m| + 150)

theorem scatterPrice_large (m : Method q.setup) : 400 ≤ scatterPrice m := by
  unfold scatterPrice
  linarith only [historyExponent_nonneg m,abs_nonneg (crudePrice m)]

theorem jet_rare (ha : s.Account X) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hj : j ≤ s.grid.k) {v : Input} (hv : ‖v‖ ≤ Real.exp (8*A)) (hF : RareFields W φ X)
    (hμ : μ ≤ ν₀) (hm : μ.real univ ≤ Real.exp (-scatterPrice m*A)) :
    Cost (μ.restrict (h.safe j)) (fun z => ‖h.jet v s.surface j z‖^2)
      (Real.exp (-100*A)) := by
  let t := scatterPrice m*A/2
  have ht : 1 ≤ t := by
    unfold t
    linarith only [mul_le_mul_of_nonneg_right (scatterPrice_large m) s.pos.le,s.large]
  have hm' : μ univ ≤ ENNReal.ofReal (Real.exp (-2*t)) := by
    rw [show -2*t = -scatterPrice m*A by unfold t; ring]
    simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top μ _)] using
      ENNReal.ofReal_le_ofReal hm
  have he₀ : StrictLimits ((ν₀).restrict (h.safe j)) (s.potentialAt j) w
      (fun v => h.jet v s.surface j) :=
    fun d => path_differential d hw s.surface_coupled hj
      ((ae_restrict_mem (h.safe_meas hj)).mono fun _ hz => h.safe_good hz)
  have he : StrictLimits (μ.restrict (h.safe j)) (s.potentialAt j) w
      (fun v => h.jet v s.surface j) :=
    fun d r hr => ae_mono (Measure.restrict_mono le_rfl hμ) (he₀ d r hr)
  refine ⟨(h.jet_square hw hj v).mono_measure hμ,
    (he.second_bound (secant_rare ha hw hj hF hμ ht hm') v).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2)
    (by positivity)).trans ?_
  rw [ha.ambient,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul,
    ← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  push_cast
  unfold t scatterPrice
  linarith only [mul_nonneg (abs_nonneg (crudePrice m)) s.pos.le,s.pos]


end Gauge.Shot
end Critical.Shield.Method.Vary
