import Critical.AlarmFluxMoments
import Critical.AlarmFluxPoints
import Critical.AlarmFluxJumps

/-! The geometrically weighted source readings agree with the
centered operator probe, for the drift as well as for the jumps. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


variable {R T : ℝ} (r : Scan.Track v) (d : Scan.Probe R T)

theorem placed {Z : Type} [MeasurableSpace Z] (μ : Measure Z) (hx : x ≤ d.stop)
    (U : Z → UnitTorusOperator) :
    (fun z => (Real.exp x/R)^2*observed μ id
      (fun z => (radiusTime x)⁻¹ • raw (Force.eighth x) (U z))
      (d.test (radiusTime x/8)) z) = centeredKernelStatistic μ (fun z => eval d (U z)) := by
  let ψ := d.test (radiusTime x/8)
  let F (z) := (radiusTime x)⁻¹ • raw (Force.eighth x) (U z)
  have he (z) : (Real.exp x/R)^2*physicalKernelSourceCellPairing (joint (F ∘ id)) ψ univ z =
      eval d (U z) := by
    change (Real.exp x/R)^2 * (∫ p in (univ: Set UnitTorus) ×ˢ univ,
      ψ p * ((radiusTime x)⁻¹ * raw (Force.eighth x) (U z) p) ∂haar) = (R^2)⁻¹ * d.eval (U z)
    simp_rw [mul_left_comm (ψ _) (radiusTime x)⁻¹]
    rw [integral_const_mul,← mul_assoc,← d.pair x hx (U z)]
    have hc : (Real.exp x/R)^2 * (radiusTime x)⁻¹ = (R^2)⁻¹ := by
      rw [radiusTime,div_pow,div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ (by positivity),one_mul]
    rw [hc]
    rfl
  funext z
  change (Real.exp x/R)^2 * (physicalKernelSourceCellPairing (joint (F ∘ id)) ψ univ z -
    ∫ u, physicalKernelSourceCellPairing (joint (F ∘ id)) ψ univ u ∂μ) =
      eval d (U z) - ∫ u, eval d (U u) ∂μ
  rw [mul_sub,← integral_const_mul]
  simp_rw [he]

theorem drift_eq (j : ℕ) {x : ℝ} (hR : x ≤ d.stop) :
    drift r d j x = slope r j x R (d.test (radiusTime x/8)) :=
  (placed d _ hR _).symm

theorem place_jump (h : v.p.Origin W φ L B) (hj : j < r.k) (hR : r.logRadius (j+1) ≤ d.stop) :
    let x := r.logRadius (j+1)
    (fun z => reading r d (j+1) x z - reading r d j x z) =
      pulse r j R (d.test (radiusTime x/8)) := by
  intro x
  have hl := r.ordered j hj.le
  have hr := r.ordered (j+1) hj
  obtain ⟨⟨u⟩,_,_⟩ := path_moments r d h hj.le (Set.Subset.refl _)
  obtain ⟨⟨w⟩,_,_⟩ := path_moments r d h hj (Set.Subset.refl _)
  have he : changeAt r j =
      fun z => (radiusTime x)⁻¹ • raw (Force.eighth x) (J r (j+1) x z - J r j x z) := by
    funext z
    rw [raw_sub,smul_sub]
    rfl
  unfold pulse
  rw [he,← Scan.jump_radius r hj,placed d _ hR]
  funext z
  simp only [reading,centeredKernelStatistic,map_sub]
  rw [integral_sub (w.int (left_mem_Icc.mpr hr)) (u.int (right_mem_Icc.mpr hl))]
  ring

end Critical.Shield.Alarm.OffBall.Source.Mark

