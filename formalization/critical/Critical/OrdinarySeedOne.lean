import Critical.OrdinarySeedQuadratic
import Critical.MeanSeedLaw
import FixedMass.PhysicalMarkedInitialProjection

/-! The counterterm is a scalar times the identity kernel. Preserving the
inner product before taking its norm gives the same spatial exponential. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Scan
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {c H D κ : ℝ} {n : ℕ}

local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

variable {α J : ℝ} {W φ}


theorem exact_mean (h : v.p.Born W φ L B c) {t : ℝ} (ht : 0 < t)
    (u : UnitTorus × UnitTorus) (hD : 0 ≤ D)
    (he : eLpNorm (fun z => physicalHeatSmoothedKernel ht (first v z) u) 1 (supply P) ≤
      ENNReal.ofReal D) :
    ‖∫ z, startEntry ht v u z ∂supply P‖ ≤
      |c-1| * ‖physicalHeatSmoothedKernel ht 1 u‖ + D := by
  let R (z : Space Ω) := physicalHeatSmoothedKernel ht (first v z) u
  have hr : MemLp R 1 (supply P) :=
    ⟨(first_meas h.origin ht u).aestronglyMeasurable,lt_of_le_of_lt he ENNReal.ofReal_lt_top⟩
  have hi := hr.integrable le_rfl
  have hb : ‖∫ z, R z ∂supply P‖ ≤ D := by
    refine (norm_integral_le_integral_norm R).trans ?_
    rw [← ENNReal.ofReal_le_ofReal_iff hD,ofReal_integral_norm_eq_lintegral_enorm hi,
      ← eLpNorm_one_eq_lintegral_enorm]
    exact he
  let f := physicalHeatVector ht u.1
  let g := physicalHeatVector ht u.2
  have hx : Integrable (startEntry ht v u) (supply P) :=
    (start_mem (n := 1) h.origin ht u).integrable (by simp)
  have hl : (∫ z, startEntry ht v u z ∂supply P) - (∫ z, R z ∂supply P) =
      ((-(c-1):ℝ):ℂ)*⟪f,g⟫_ℂ := by
    rw [← integral_sub hx hi]
    refine Eq.trans ?_ (mean_linear (Seed.copy W 0) φ v.p.i h.origin.start.hb.le (c-1) f g)
    apply integral_congr_ae
    filter_upwards with z
    dsimp only [startEntry,R]
    rw [← physicalHeatSmoothedKernel_sub_operator,first,(multiplier h z).2,
      ← sub_eq_add_neg,sub_sub_cancel]
    rfl
  rw [sub_eq_iff_eq_add.mp hl]
  refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) hb)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_neg]
  rfl


theorem diagonal_spread (η : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 0 < r → ∀ {t : ℝ} (ht : 0 < t),
      t = 1/16*r^2 → 2*t ≤ 1 → ∀ x y : UnitTorus,
      ‖physicalHeatSmoothedKernel ht 1 (x,y)‖ ≤ C/r^4 * Real.exp (-(η*(dist x y/r))) := by
  obtain ⟨A,hA,ha⟩ := exists_unitTorusHeat_gaussian_bound
  refine ⟨64*A*Real.exp (η^2),by positivity,?_⟩
  intro r hr t ht he hu x y
  rw [physicalHeatSmoothedKernel_one_eq,Complex.norm_real,Real.norm_of_nonneg
    (show 0 ≤ compactTorusHeat4 1 (t+t) (x-y) from periodHeat4Real_nonneg _ _ _)]
  refine (ha (add_pos ht ht) (by linarith only [hu]) (x-y)).trans ?_
  rw [dist_zero_right,← dist_eq_norm,he]
  have hw : Real.exp (-(dist x y^2) / (8*(1/16*r^2+1/16*r^2))) ≤
      Real.exp (η^2)*Real.exp (-(η*(dist x y/r))) := by
    rw [← Real.exp_add,Real.exp_le_exp,
      show -(dist x y^2) / (8*(1/16*r^2+1/16*r^2)) = -(dist x y/r)^2 by field_simp; ring]
    linarith only [sq_nonneg (η-dist x y/r),sq_nonneg η,sq_nonneg (dist x y/r)]
  refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ A * (1/16*r^2+1/16*r^2)⁻¹ ^ 2)).trans_eq ?_
  field_simp
  ring

end Critical.Shield.Alarm.OffBall.Source.Boot
