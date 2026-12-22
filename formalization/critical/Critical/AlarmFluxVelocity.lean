import Critical.AlarmFluxRead
import Critical.JointScanMarked

/-! The derivative of the mark is a mixed contraction of the
ordinary and marked heat kernels. The mark is measured in units
of the squared current radius before the contraction. -/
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


theorem raw_smul {t : ℝ} (ht : 0 < t) (c : ℝ) (U : UnitTorusOperator) :
    raw ht (c • U) = c • raw ht U := by
  ext ⟨x,y⟩
  change (⟪physicalHeatVector ht x,(c • U) (physicalHeatVector ht y)⟫_ℂ).re =
    c * (⟪physicalHeatVector ht x,U (physicalHeatVector ht y)⟫_ℂ).re
  rw [ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_right,Complex.re_ofReal_mul]

theorem raw_add {t : ℝ} (ht : 0 < t) (U V : UnitTorusOperator) :
    raw ht (U+V) = raw ht U + raw ht V := by
  ext ⟨x,y⟩
  simp only [raw,ContinuousMap.coe_mk,ContinuousMap.add_apply,physicalHeatSmoothedKernel,
    ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re]

theorem raw_sub {t : ℝ} (ht : 0 < t) (U V : UnitTorusOperator) :
    raw ht (U-V) = raw ht U - raw ht V := by
  rw [eq_sub_iff_add_eq,← raw_add,sub_add_cancel]

def mixedSlot (M F G : Test) : Test := triple M (F+G) - triple M F - triple M G

theorem mixed_eq (a : RealAxis.HeatSymbol) (x : ℝ) (U V : UnitTorusOperator)
    (hu : ∀ f g, ⟪U f,g⟫_ℂ = ⟪f,U g⟫_ℂ)
    (hu' : ∀ f, unitTorusL2Conjugation (U f) = U (unitTorusL2Conjugation f))
    (hv : ∀ f g, ⟪V f,g⟫_ℂ = ⟪f,V g⟫_ℂ)
    (hv' : ∀ f, unitTorusL2Conjugation (V f) = V (unitTorusL2Conjugation f))
    (c : ℝ) :
    c • raw (Force.eighth x) (V*connector a x*U + U*connector a x*V) =
      mixedSlot (Gaussian.link a x) (raw (Force.eighth x) U) (c • raw (Force.eighth x) V) := by
  let D := connector a x
  let W := c • V
  have hw (f g) : ⟪W f,g⟫_ℂ = ⟪f,W g⟫_ℂ := by
    unfold W
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,← Complex.coe_smul,
      ← Complex.coe_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,hv]
  have hw' (f) : unitTorusL2Conjugation (W f) = W (unitTorusL2Conjugation f) := by
    unfold W
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,map_smul,hv']
  have hs (f g) : ⟪(U+W) f,g⟫_ℂ = ⟪f,(U+W) g⟫_ℂ := by
    simp only [ContinuousLinearMap.add_apply,inner_add_left,inner_add_right,hu,hw]
  have hs' (f) : unitTorusL2Conjugation ((U+W) f) = (U+W) (unitTorusL2Conjugation f) := by
    simp only [ContinuousLinearMap.add_apply,map_add,hu',hw']
  have he : c • (V*D*U+U*D*V) = (U+W)*D*(U+W) - U*D*U - W*D*W := by
    unfold W
    simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_add]
    abel
  rw [mixedSlot,← raw_smul,← raw_smul,← raw_add,← velocity_pair _ _ _ hs hs',
    ← velocity_pair _ _ _ hu hu',← velocity_pair _ _ _ hw hw',← raw_sub,← raw_sub]
  exact congrArg (raw (Force.eighth x)) he

variable (r : Scan.Track v)

theorem J_real (h : v.p.Origin W φ L B) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (z : Space Ω) (f : UnitTorusL2) :
    unitTorusL2Conjugation (J r j x z f) = J r j x z (unitTorusL2Conjugation f) := by
  let b := Classical.choice (r.exists_field h.regular hj hx z)
  have hi (u) : unitTorusL2Conjugation (b.R u) = b.R (unitTorusL2Conjugation u) := by
    let l : UnitTorusDomain := ⟨b.R u,b.eqn.inDomain _⟩
    have hc := b.eqn.inverse_apply (unitTorusDomainConjugation l)
    rw [h.reflects j z (pos x),show Local.op v.p.a ((v.p.pre j).A z) (radiusTime x) l = u from b.eqn.apply_inverse _] at hc
    exact hc.symm
  rw [J_eq r h b]
  have hk (g) : unitTorusL2Conjugation ((v.p.pre j).V z g) =
      (v.p.pre j).V z (unitTorusL2Conjugation g) := h.real j z g
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.mul_apply,map_sub,hk,hi]

theorem ordinary_eq (h : v.p.Origin W φ L B) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (z : Space Ω) :
    Flux.field v j false x z = r.field j x z := by
  let e := Classical.choice (r.exists_field h.regular hj hx z)
  exact (Flux.compatible h e).2.trans (r.field_eq j x z e).symm

def velocity (j : ℕ) (x : ℝ) (z : Space Ω) : UnitTorusOperator :=
  J r j x z*connector v.p.a x*r.field j x z + r.field j x z*connector v.p.a x*J r j x z

theorem velocity_eq (h : v.p.Origin W φ L B) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (z : Space Ω) :
    Flux.slope v j true x z = velocity r j x z := by
  simp only [Flux.slope,if_true,velocity,J,ordinary_eq r h hj hx]

theorem velocity_sample (h : v.p.Origin W φ L B) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (z : Space Ω) :
    (radiusTime x)⁻¹ • raw (Force.eighth x) (velocity r j x z) =
      mixedSlot (Gaussian.link v.p.a x) (raw (Force.eighth x) (r.field j x z))
        (sample (Force.eighth x) r j x z) :=
  mixed_eq _ _ _ _ (r.field_symm h hj hx z) (Scan.field_real r h hj hx z)
    (Flux.symmetric h (hj.trans r.prior) hx z true) (J_real r h hj hx z) _

end Critical.Shield.Alarm.OffBall.Source.Mark

