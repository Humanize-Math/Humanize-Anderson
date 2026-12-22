import Critical.TransitMomentGrid
import Critical.AlarmMassSlices
import Critical.TransitHeatFarHeat

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set
open scoped FixedMass NNReal InnerProductSpace
local instance transitMomentSourceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
namespace Gauge.Strip
open Alarm.OffBall
open scoped MeasureTheory ProbabilityTheory

local notation "μ" => (volume : Measure UnitTorus)

def piece (E : Set UnitTorus) (h : MeasurableSet E) : UnitTorusL2 :=
  indicatorConstLp 2 h (measure_ne_top μ E) (1:ℂ)

theorem piece_ae (E : Set UnitTorus) (h : MeasurableSet E) :
    ⇑(piece E h) =ᵐ[μ] E.indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn

theorem piece_sq (E : Set UnitTorus) (h : MeasurableSet E) :
    ‖piece E h‖^2 = (μ).real E := by
  rw [← complexL2_integral_norm_sq]
  have hi : ∫ _ in E, (1:ℝ) ∂μ = (μ).real E := by rw [setIntegral_const,smul_eq_mul,mul_one]
  rw [← hi,← integral_indicator h]
  apply integral_congr_ae
  filter_upwards [piece_ae E h] with z hz
  rw [hz]
  by_cases hs : z ∈ E <;> simp [hs]

variable {n : ℕ} {w : ℝ}

def probe (u : Cubes n) := piece _ (measurableSet_unitCoarseGridSource n u)

theorem probe_sum (hn : 0 < n) : ∑ u : Cubes n, probe u = unitVector := by
  classical
  have hh (s : Finset (Cubes n)) : ⇑(∑ i ∈ s, probe i) =ᵐ[μ]
      fun x => ∑ i ∈ s, probe i x := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (Lp.coeFn_zero ℂ 2 μ)
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add (probe i) (∑ j ∈ s, probe j),ih] with x hx h'
      rw [hx,Pi.add_apply,h',Finset.sum_insert hi]
  apply Lp.ext
  filter_upwards [eventually_all.mpr (fun i => piece_ae _ (measurableSet_unitCoarseGridSource n i)),
    hh Finset.univ,Alarm.Mass.unit_ae] with x hx he h₀
  obtain ⟨i,hi⟩ := (unitCoarseGrid_partition hn).2 x
  rw [he,h₀,Finset.sum_eq_single i]
  · rw [probe,hx,indicator_of_mem hi]
  · intro j _ hj
    rw [probe,hx,indicator_of_not_mem (Set.disjoint_left.mp ((unitCoarseGrid_partition hn).1 hj.symm) hi)]
  · simp

theorem probe_size (hn : 0 < n) (hq : 1/(n:ℝ) ≤ w) (u : Cubes n) :
    ‖probe u‖ ≤ w^2 := by
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [probe,piece_sq,Measure.real_def,volume_unitCoarseGridSource hn,ENNReal.toReal_ofReal
    (by positivity),← pow_mul]
  exact pow_le_pow_left₀ (by positivity) hq 4

def normalized (w : ℝ) (u : Cubes n) := ((w^2)⁻¹:ℝ) • probe u

theorem normalized_size (hw : 0 < w) (hn : 0 < n) (hq : 1/(n:ℝ) ≤ w) (u : Cubes n) :
    ‖normalized w u‖ ≤ 1 := by
  rw [normalized,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (inv_mul_le_iff₀ (by positivity : 0 < w^2)).mpr (by simpa using probe_size hn hq u)

theorem normalized_weight (hw : 0 < w) (hu : w ≤ 1) (hn : 0 < n) (hq : 1/(n:ℝ) ≤ w)
    (u : Cubes n) :
    ‖Decay.weight (screeningDistanceWeight (unitCoarseGridCentre n u) w 1)
      (normalized w u)‖ ≤ Real.exp 5 := by
  refine le_trans ?_ (mul_le_of_le_one_right (Real.exp_pos _).le (normalized_size hw hn hq u))
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  let ψ := screeningDistanceWeight (unitCoarseGridCentre n u) w 1
  filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight ψ) (normalized w u),
    Lp.coeFn_smul ((w^2)⁻¹:ℝ) (probe u),piece_ae _ (measurableSet_unitCoarseGridSource n u)]
    with x hx he hp
  rw [Decay.weight,hx,norm_mul]
  by_cases hz : x ∈ unitCoarseGridSource n u
  · have hd := Metric.mem_closedBall.mp (unitCoarseGridSource_subset_ball hn u hz)
    have hb : ψ x ≤ 5 := by
      refine (screeningDistanceWeight_bounds _ _ hw hu zero_le_one).2.trans ?_
      rw [one_div,inv_mul_le_iff₀ hw]
      linarith only [mul_le_mul_of_nonneg_right Real.pi_le_four (dist_nonneg (x:=x)
        (y:=unitCoarseGridCentre n u)),hd,hq]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    change ‖(Real.exp (ψ x):ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr hb
  · rw [normalized,he,Pi.smul_apply,probe,hp,indicator_of_not_mem hz,smul_zero,norm_zero,mul_zero,
      mul_zero]

end Gauge.Strip
end Critical.Shield.Method.Vary
