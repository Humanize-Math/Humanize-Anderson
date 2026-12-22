import Critical.JointOffGaussianLink
import Critical.AlarmRealVector

/-! The actual velocity of the retained process at any interior
log-radius has the triple-kernel representative. This identifies the
random variable to which the localized source estimate applies. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

theorem velocity_pair (a : RealAxis.HeatSymbol) (x : ℝ) (V : UnitTorusOperator)
    (hs : ∀ f g, ⟪V f,g⟫_ℂ = ⟪f,V g⟫_ℂ)
    (hr : ∀ f, unitTorusL2Conjugation (V f) = V (unitTorusL2Conjugation f)) :
    raw (Force.eighth x) (V * connector a x * V) =
      triple (Gaussian.link a x) (raw (Force.eighth x) V) := by
  ext ⟨u,v⟩
  let H := Force.H x
  let F (z : space) := ⟪V (H u),H z.1⟫_ℂ * Force.kernel a x z * ⟪H z.2,V (H v)⟫_ℂ
  have hc : Continuous F :=
    ((continuous_const.inner ((Force.h_cont x).comp continuous_fst)).mul (Force.kernel_cont a x)).mul
      (((Force.h_cont x).comp continuous_snd).inner continuous_const)
  have hi : Integrable F haar := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫ z, F z ∂haar) = ⟪H u,(V*connector a x*V) (H v)⟫_ℂ := by
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,← hs]
    exact Force.resolve a x (V (H u)) (V (H v))
  change (⟪H u,(V*connector a x*V) (H v)⟫_ℂ).re =
    ∫ z, (⟪H u,V (H z.1)⟫_ℂ).re * (Force.kernel a x z).re * (⟪H z.2,V (H v)⟫_ℂ).re ∂haar
  rw [← he]
  refine (integral_re hi).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with z
  have h (p q : UnitTorus) : ((⟪H p,V (H q)⟫_ℂ).re : ℂ) = ⟪H p,V (H q)⟫_ℂ :=
    physicalHeatSmoothedKernel_real_of_conjugation (Force.eighth x) V hr p q
  change (F z).re = _
  unfold F
  rw [hs,← h u z.1,← h z.2 v]
  simp [Complex.mul_re]

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  (r : v.Retained) {j : ℕ} {x : ℝ}

theorem field_real (h : v.p.Origin W φ L B) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (z : Space Ω) (f : UnitTorusL2) :
    unitTorusL2Conjugation (r.field j x z f) = r.field j x z (unitTorusL2Conjugation f) := by
  let b := Classical.choice (r.exists_field h.regular hj hx z)
  have hi (u) : unitTorusL2Conjugation (b.R u) = b.R (unitTorusL2Conjugation u) := by
    let l : UnitTorusDomain := ⟨b.R u,b.eqn.inDomain _⟩
    have hc := b.eqn.inverse_apply (unitTorusDomainConjugation l)
    rw [h.reflects j z (sq_pos_of_pos (Real.exp_pos x)),show Local.op v.p.a ((v.p.pre j).A z) (Real.exp x ^ 2) l = u from b.eqn.apply_inverse _] at hc
    exact hc.symm
  have he := r.field_eq j x z
  rw [min_eq_left hj] at he
  rw [he b]
  have hk (g) : unitTorusL2Conjugation ((v.p.pre j).V z g) =
      (v.p.pre j).V z (unitTorusL2Conjugation g) := h.real j z g
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mul_apply,map_add,map_neg,hk,hi]

def slope (j : ℕ) (x : ℝ) (ψ : Test) : Space Ω → ℝ :=
  observed (supply P) id (raw (Force.eighth x) ∘ r.velocity j x) ψ

theorem slope_eq (h : v.p.Origin W φ L B) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (ψ : Test) :
    slope r j x ψ = insertion (supply P) (Force.eighth x) (r.field j x)
      (Gaussian.link v.p.a x) ψ := by
  have he : raw (Force.eighth x) ∘ r.velocity j x =
      triple (Gaussian.link v.p.a x) ∘ raw (Force.eighth x) ∘ r.field j x :=
    funext fun z => velocity_pair _ _ _ (r.field_symm h hj hx z) (field_real r h hj hx z)
  rw [slope,insertion,he]

end Critical.Shield.Alarm.OffBall.Source
