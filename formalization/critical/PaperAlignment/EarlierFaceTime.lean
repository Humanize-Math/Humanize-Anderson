import PaperAlignment.EarlierMarks
import Critical.FixedTrackTime
import Critical.AnnulusPointPrice
import FixedMass.PhysicalCutoffIncrement

/-! Continuity of the physically tested corrected row along one closed mesh arc. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open Filter Set Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance iEarlierFaceTimeUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2700000
set_option Elab.async false
set_option maxRecDepth 3400
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "State" => Trajectory.Body
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
variable {ι : Type} {L : Filter ι}

private theorem face_apply_time {T : ι → Op} {U : Op} {f : ι → UV} {g : UV}
    (ht : Tendsto T L (𝓝 U)) (hf : Tendsto f L (𝓝 g)) :
    Tendsto (fun i => T i (f i)) L (𝓝 (U g)) :=
  ((continuous_fst.clm_apply continuous_snd : Continuous (fun p : Op × UV => p.1 p.2)).tendsto
    (U,g)).comp (ht.prodMk_nhds hf)

private theorem face_massive_identity {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (x : UnitTorus) :
    (Real.exp t:ℂ) • ((massiveHeatPath 1 t) (physicalHeatVector hu x)) =
      physicalHeatVector (add_pos ht hu) x := by
  rw [massiveHeatPath_of_pos ht,massiveHeat_eq_mass_mul_torusFourierHeat,
    ContinuousLinearMap.smul_apply,smul_smul,←Complex.ofReal_mul,←Real.exp_add,
    show t + -1*t=0 by ring,Real.exp_zero,Complex.ofReal_one,one_smul,physicalHeatVector_add ht hu]

theorem face_pulse_time {t : ι → ℝ} {u : ℝ} (ht : ∀ i, 0 < t i)
    (hu : 0 < u) (h : Tendsto t L (𝓝 u)) (x : UnitTorus) :
    Tendsto (fun i => physicalHeatVector (ht i) x) L (𝓝 (physicalHeatVector hu x)) := by
  let v := u/2
  have hv : 0 < v := half_pos hu
  have hw : 0 < u-v := by unfold v; linarith
  have hc : ContinuousAt (massiveHeatPath 1) (u-v) :=
    (continuousOn_massiveHeatPath zero_lt_one (half_pos hw)).continuousAt
      (Ici_mem_nhds (half_lt_self hw))
  have hz := h.sub (tendsto_const_nhds (x:=v))
  have ha := (Complex.continuous_ofReal.continuousAt.tendsto.comp hz.rexp).smul
    (face_apply_time (hc.tendsto.comp hz) (tendsto_const_nhds (x:=physicalHeatVector hv x)))
  have he {t : ℝ} (h₁ : 0 < t) (h₂ : 0 < t-v) :
      (Real.exp (t-v):ℂ) • ((massiveHeatPath 1 (t-v)) (physicalHeatVector hv x)) =
        physicalHeatVector h₁ x := by
    rw [face_massive_identity h₂ hv]
    have eq {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (e : p = q) :
        physicalHeatVector hp x = physicalHeatVector hq x := by subst p; rfl
    exact eq _ _ (by ring)
  rw [he hu hw] at ha
  exact ha.congr' ((hz.eventually (lt_mem_nhds hw)).mono fun i hi => he (ht i) hi)

theorem face_time_step (b : Contact Z δ) (fa : b.a = a.a) (fb : b.b = a.b) (z : Z)
    (v : State) (D : Op) :
    let T := b.a.L b.s - a.a.L a.s
    b.G z - a.G z = -(b.G z * (T * a.G z)) ∧
    markedLeg b z v D - markedLeg a z v D = -(markedLeg b z v D * (T * a.G z)) := by
  intro T
  have he (f : UV) : lift b z f = lift a z f - lift b z (T (a.G z f)) := by
    let u := lift a z f
    have hu : a.T z u = f := (a.inverse z).apply_inverse f
    have hv : b.T z u = f + T (a.G z f) := by
      conv_rhs => lhs; rw [← hu]
      unfold Contact.T T
      rw [RealAxis.HeatSymbol.screened_apply,RealAxis.HeatSymbol.screened_apply,
        fa,fb,ContinuousLinearMap.sub_apply]
      change _ + a.a.L b.s (a.G z f) = _ + a.a.L a.s (a.G z f) + _
      abel
    have hi := (b.inverse z).inverse_apply u
    rw [hv,map_add] at hi
    exact Subtype.ext (eq_sub_of_add_eq hi)
  have hg (f : UV) : b.G z f = a.G z f - b.G z (T (a.G z f)) := congrArg Subtype.val (he f)
  constructor
  · refine ContinuousLinearMap.ext fun f => ?_
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.neg_apply,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply,hg f]
    abel
  refine ContinuousLinearMap.ext fun f => ?_
  simp only [markedLeg,ContinuousLinearMap.sub_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply]
  have h : ∀ (c : Contact Z δ) g, insertion c z v g = kineticJet v (lift c z g) :=
    fun _ _ => rfl
  rw [h b f,he f,h a,h b,hg f,map_sub,map_sub]
  abel

theorem face_report_time (b : ι → Contact Z δ) (fa : ∀ i, (b i).a = a.a)
    (fb : ∀ i, (b i).b = a.b) (ht : Tendsto (fun i => (b i).s) L (𝓝 a.s))
    (z : Z) (v : State) (D : Op) (p : UnitTorus × UnitTorus) :
    Tendsto (fun i => Reading.report (b i).positive (sandwich (b i) z v D) p) L
      (𝓝 (Reading.report a.positive (sandwich a z v D) p)) := by
  let T i := (b i).a.L (b i).s - a.a.L a.s
  have ht₀ : Tendsto (fun i => (b i).S) L (𝓝 a.S) := by
    simpa only [Contact.S, RealAxis.HeatSymbol.time] using ht.neg.rexp.pow 2
  have ht₁ : Tendsto T L (𝓝 0) := by
    have hu := (Lens.FixedTrack.L_cont a.a).continuousAt.tendsto.comp ht
    simpa only [T,fa,Function.comp_def,sub_self] using hu.sub
      (tendsto_const_nhds (x:=a.a.L a.s))
  have he := fun i => face_time_step a (b i) (fa i) (fb i) z v D
  have hz : Tendsto (fun i => ‖T i * a.G z‖) L (𝓝 0) := by
    simpa only [zero_mul,norm_zero] using (ht₁.mul (tendsto_const_nhds (x:=a.G z))).norm
  have hg : Tendsto (fun i => (b i).G z) L (𝓝 (a.G z)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hp : Tendsto (fun i => ((b i).S/δ)*‖T i * a.G z‖) L (𝓝 0) := by
      simpa only [mul_zero] using (ht₀.div_const δ).mul hz
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (.of_forall fun i => ?_) hp
    rw [(he i).1,norm_neg]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((b i).solve z).choose_spec.2
      (norm_nonneg _))
  have hm : Tendsto (fun i => markedLeg (b i) z v D) L (𝓝 (markedLeg a z v D)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hp : Tendsto (fun i => earlierLegFee (b i) z v D) L (𝓝 (earlierLegFee a z v D)) := by
      simp only [earlierLegFee,fb]
      exact (((tendsto_const_nhds.mul (((tendsto_const_nhds.add
        (tendsto_const_nhds.mul ht₀)).add tendsto_const_nhds))).mul tendsto_const_nhds).add
          (ht₀.mul tendsto_const_nhds)).div_const _
    have hp' : Tendsto (fun i => earlierLegFee (b i) z v D * ‖T i * a.G z‖) L (𝓝 0) := by
      simpa only [mul_zero] using hp.mul hz
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (.of_forall fun i => ?_) hp'
    rw [(he i).2,norm_neg]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (earlier_marked_norm _ _ _ _)
      (norm_nonneg _))
  have hb : Tendsto (fun i => (b i).base) L (𝓝 a.base) := by
    simp only [Contact.base,cutoffGreenSymbol,freeHeatSymbol,mul_one,div_one]
    exact tendsto_const_nhds.sub ht₀.neg.rexp
  have hc : Tendsto (fun i => sandwich (b i) z v D) L (𝓝 (sandwich a z v D)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((hb.pow 2).inv₀ (pow_ne_zero _ a.base_pos.ne')).neg).smul (hg.mul hm)
  have hp := face_pulse_time (fun i => show 0 < (b i).S/16 by exact div_pos (b i).positive (by norm_num))
    (div_pos a.positive (by norm_num)) (ht₀.div_const 16)
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (ht₀.pow 3)).mul
    ((hp p.1).inner (face_apply_time hc (hp p.2)))

end Critical.Shield.Method.Vary.Gauge.Shot