import Critical.ClockProfileProbeIdentity
import Critical.AlarmRealVector

/-! The real screened inverse pairs opposite frequencies without an odd first difference. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}


open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}


variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))


open TwoLoop.Physical.Projection
variable {b : Visit (law P : Measure (Space Ω)) scope}


open TwoLoop.Physical TwoLoop.Return.Difference
variable {r : b.Retained} {j : ℕ} {t : ℝ}

theorem even_mode (h : b.p.Origin W φ L B) (hj : j ≤ r.k)
    (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (k : Grid 4) :
    M r j (-k) t = M r j k t := by
  apply integral_congr_ae
  filter_upwards with z
  let e := Classical.choice (r.exists_field h.regular hj ht z)
  have hi (u) : unitTorusL2Conjugation (e.R u) = e.R (unitTorusL2Conjugation u) := by
    let l : UnitTorusDomain := ⟨e.R u,e.eqn.inDomain _⟩
    have hc := e.eqn.inverse_apply (unitTorusDomainConjugation l)
    rw [h.reflects j z (sq_pos_of_pos (Real.exp_pos t)),show Local.op b.p.a ((b.p.pre j).A z) ((Real.exp t)^2) l = u from
      e.eqn.apply_inverse _] at hc
    exact hc.symm
  have hk (f) : unitTorusL2Conjugation ((b.p.pre j).V z f) =
      (b.p.pre j).V z (unitTorusL2Conjugation f) := h.real _ _ _
  have hf (f) : unitTorusL2Conjugation (r.field j t z f) =
      r.field j t z (unitTorusL2Conjugation f) := by
    have he := r.field_eq j t z
    rw [min_eq_left hj] at he
    rw [he e]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.mul_apply,map_neg,map_add,hk,hi]
  change (⟪torusOperatorMode 1 (-k),r.field j t z (torusOperatorMode 1 (-k))⟫_ℂ).re =
    (⟪torusOperatorMode 1 k,r.field j t z (torusOperatorMode 1 k)⟫_ℂ).re
  rw [← unitTorusL2Conjugation_mode,← hf,inner_unitTorusL2Conjugation,Complex.conj_re]

theorem directional_mode (h : b.p.Origin W φ L B) (hj : j ≤ r.k)
    (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (k : Grid 4) :
    |M r j 0 t - M r j k t| ≤ ∫ z, ‖TwoLoop.Physical.Projection.weighted t k (Force.tensor μ₀ (r.field j t) t) z‖ := by
  refine le_trans (le_of_eq ?_) (projected_bound (μ := μ₀) k (r.inputs h hj ht))
  change |M r j 0 t - M r j k t| = |M r j 0 t - (M r j k t+M r j (-k) t)/2|
  rw [even_mode h hj ht,add_self_div_two]

theorem trace_size {G : KineticMatrix} {a : ℝ} (hg : 0 < Real.sqrt G.det)
    (hG : matrixCube G (1/8)) (he : ∀ i l, |M r j 0 t - M r j (direction i l) t| ≤ a)
    (h : b.p.Origin W φ L B) (hj : j ≤ r.k) (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    |T r j G t| ≤ 4*a := by
  have hz : TwoLoop.Physical.trace G (fun _ => 0) = 0 := by
    have hh : TwoLoop.Physical.matrix (fun _ => 0) = 0 := by
      ext i l
      simp [TwoLoop.Physical.matrix,TwoLoop.Physical.diff,Critical.Coordinates.extract]
    simp [TwoLoop.Physical.trace,hh]
  rw [TwoLoop.Physical.T,← sub_zero (TwoLoop.Physical.trace _ _),← hz]
  apply trace_jump hG hg
  intro i l
  simp only [TwoLoop.Physical.diff,even_mode h hj ht,add_self_div_two,sub_self,zero_div,
    sub_zero,abs_div,abs_of_pos (zero_lt_one.trans_le unit_range.1)]
  exact (div_le_self (abs_nonneg _) unit_range.1).trans (he i l)

end Critical.Shield.Method
