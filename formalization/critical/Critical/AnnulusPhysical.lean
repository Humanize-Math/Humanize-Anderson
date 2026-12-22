import Critical.AnnulusMode
import Critical.AnnulusSquare
import Critical.ClockThermalIntegrate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularPhysicalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)



namespace Shot
variable (p : g.Shot y) (h : g.Room w)
  {v : Input} {U : (ℕ → Ω) → Operator} {D : ℝ}
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime y
local notation "E₀" => h.safe (g.grid.firstFace y)

open Tangent


open Lens.Annular
open LinearFlow.Meter

theorem shot_unit (p : g.Shot y) : radiusTime y ≤ 1 := by
  have hh : g.grid.logPoint g.grid.k = -β*A := final_radius (g.sample 0)
  have he := p.arc.2.trans ((g.grid.log_terminal _).trans_eq hh)
  have hy : y ≤ 0 := he.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.beta.le) g.pos.le)
  exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr hy)

include h in
theorem sample_bound (z : ℕ → Ω) : ‖p.sampleFunctional w z‖ ≤ (4/β)^2 := by
  have ht := Mass.pos y
  have he : Real.exp (-t₀)*(t₀+1) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero])
  have hg : (c₀).S/2 ≤ refValue y := by
    have hh : t₀/2 ≤ 1 - Real.exp (-t₀) := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < t₀+1)
      nlinarith only [he,mul_le_mul_of_nonneg_left p.shot_unit ht.le]
    change RealAxis.HeatSymbol.time (-y)/2 ≤ cutoffGreenSymbol (RealAxis.HeatSymbol.time (-y)) 1
    rw [show RealAxis.HeatSymbol.time (-y) = t₀ by
      unfold RealAxis.HeatSymbol.time;rw [neg_neg];rfl]
    simpa [cutoffGreenSymbol,freeHeatSymbol] using hh
  have hb := q.beta
  refine (p.sample_cost h z).trans ?_
  rw [abs_of_pos (inv_pos.mpr (sq_pos_of_pos (ref_pos y))),← inv_pow,← mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr (ref_pos y).le)
    (div_nonneg (c₀).positive.le (by positivity)))
  rw [inv_mul_le_iff₀ (ref_pos y),← mul_div_assoc,le_div_iff₀ hb,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity : 0 < β/2)]
  nlinarith only [mul_le_mul_of_nonneg_right hg hb.le]

variable {d : MotionData g U} (a : d.Annuli)

theorem measured_annular (e : a.Evolves (c₀).b.V M)
    (hK : (4/β)^2*M ≤ a.K) : p.Annular w U :=
  annular_of_read d (a.observe (p.sampleSensor h) e (p.sample_bound h) hK)

theorem measured_thermal (e : a.Evolves (c₀).b.V M) (hm : 0 ≤ M)
    (hK : meanPrice β/t₀*(195/β)^2*M ≤ a.K) : p.thermalMotion h U := by
  have hu : 1 ≤ meanPrice β/t₀ :=
    (le_div_iff₀ (Mass.pos y)).mpr (by rw [one_mul];exact p.shot_unit.trans (mean_price q.beta))
  refine ⟨d,fun k hk => a.observe (p.modeSensor h k) e (p.mode_cost h p.shot_unit hk) ?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _) hu) hm).trans hK
  · let c := (p.modeSensor h 0).centered (∫ z, p.observedMode 0 w z ∂ν₀)
    refine a.observe c e (K:=meanPrice β/t₀*(195/β)^2) ?_ hK
    intro z
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (zero_le_one.trans hu)
      (sq_nonneg _)) ?_
    intro T
    rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul (p.center_range h p.shot_unit z)
      (((p.modeFunctional h 0 z).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (p.mode_cost h p.shot_unit (Or.inl rfl) z) (norm_nonneg _)))
      (norm_nonneg _) (zero_le_one.trans hu)

end Shot
end Gauge
end Critical.Shield.Method.Vary
