import Critical.AlarmFinite
import Critical.AlarmWeight
import FixedMass.PhysicalHeatDomainWeighted

/-! Compact approximations to the distorted heat vectors. A short
source is propagated through the potential, then through the screened
inverse. Only the latter costs an exponential tail. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 2200

open Readout Modes Seed Decay

def Close (f : UnitTorusL2) (x : UnitTorus) (R E : ℝ) : Prop :=
  ∃ g : UnitTorusL2, Inside g x R ∧ ‖g‖ ≤ ‖f‖ ∧ ‖f-g‖ ≤ E

variable {x : UnitTorus} {R D E κ w M : ℝ} {f g : UnitTorusL2}

private theorem of_outer
    (h : ‖restrictedTorusL2 (testing R x)ᶜ measurableSet_closedBall.compl f‖ ≤ E) :
    Close f x R E := by
  let S := testing R x
  have hs : MeasurableSet S := measurableSet_closedBall
  let u := restrictedTorusL2 S hs f
  let v := restrictedTorusL2 Sᶜ hs.compl f
  have hu : ⇑u =ᵐ[(volume : Measure UnitTorus)] S.indicator f := MemLp.coeFn_toLp _
  have hv : ⇑v =ᵐ[(volume : Measure UnitTorus)] Sᶜ.indicator f := MemLp.coeFn_toLp _
  refine ⟨u,?_,?_,?_⟩
  · filter_upwards [hu] with y hy h'
    rw [hy,indicator_of_not_mem (show y ∉ S from h')]
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hu] with y hy
    by_cases h' : y ∈ S <;> simp [hy,h']
  · have he : f-u = v := by
      apply Lp.ext
      filter_upwards [hu,hv,Lp.coeFn_sub f u] with y hy hz he
      rw [he,Pi.sub_apply,hy,hz]
      by_cases h' : y ∈ S <;> simp [h']
    rw [he]
    exact h

theorem close_of_inside (hg : Inside g x R) (h : ‖f-g‖ ≤ E) :
    Close f x R E := by
  refine of_outer (le_trans ?_ h)
  let S := testing R x
  have hs : MeasurableSet S := measurableSet_closedBall
  have hv : ⇑(restrictedTorusL2 Sᶜ hs.compl f) =ᵐ[(volume : Measure UnitTorus)]
      Sᶜ.indicator f := MemLp.coeFn_toLp _
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hg,hv,Lp.coeFn_sub f g] with y hy hz he
  rw [hz,he,Pi.sub_apply]
  by_cases h' : y ∈ S
  · rw [indicator_of_not_mem (show y ∉ Sᶜ from fun h => h h'),norm_zero]
    exact norm_nonneg _
  · rw [hy h',sub_zero,indicator_of_mem (show y ∈ Sᶜ from h')]

theorem close_source (hw : 0 < w) (hu : w ≤ 1) (hk : 0 ≤ κ) (D : ℝ)
    (h : ‖Decay.weight (screeningDistanceWeight x w κ) f‖ ≤ M) :
    Close f x (D*w) (Real.exp (-(2*κ/3)*D)*M) := by
  have hh : ∀ z ∈ (testing (D*w) x)ᶜ, (2*κ/3)*D ≤ screeningDistanceWeight x w κ z := by
    intro z hz
    refine le_trans ?_ (screeningDistanceWeight_bounds x z hw hu hk).1
    have hz' : D*w ≤ dist z x := le_of_not_ge hz
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hz' (by norm_num : (0:ℝ) ≤ 2))
      (by norm_num : (0:ℝ) ≤ 3)) (by positivity : 0 ≤ κ/w))
    field_simp
    ring
  apply of_outer
  rw [neg_mul]
  exact (norm_restricted_le_of_exponentialWeight _ measurableSet_closedBall.compl hh f).trans
    (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)

variable {a : RealAxis.HeatSymbol} {d : Kinetic} {δ : ℝ} {p : Medium a d (w^2) δ}

private theorem transfer_core (hw : 0 < w) (hu : w ≤ 1) (hk : 0 ≤ κ)
    (ht : p.Transfer w κ) (hT : 2/δ*w^2 ≤ M) (hM : 0 ≤ M)
    (hf : Inside f x (D*w)) (R : ℝ) :
    Close (p.step.R f) x (R*w)
      (M*(Real.exp (1+κ*(1+2*Real.pi*D)-(2*κ/3)*R)*‖f‖)) := by
  let ψ := shell x w κ (R*w)
  have he : ∀ z ∈ (testing (R*w) x)ᶜ, 0 ≤ ψ z := by
    intro z hz
    exact (shell_zero x hw hu hk _ z (lt_of_not_ge hz)).symm.le
  have hc : ∀ z ∈ testing (D*w) x, ψ z ≤ 1+κ*(1+2*Real.pi*D)-(2*κ/3)*R := by
    intro z hz
    have hl := (screeningDistanceWeight_bounds x z hw hu hk).2
    have hh : screeningDistanceWeight x w κ z ≤ κ*(1+2*Real.pi*D) := by
      have hh : dist z x ≤ D*w := hz
      refine (hl.trans (mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*Real.pi)) w)
        (by positivity : 0 ≤ κ/w))).trans_eq ?_
      field_simp
      ring
    refine (cap_bound (screeningDistanceWeight x w κ z - (2*κ/3)*(R*w/w))).trans ?_
    rw [mul_div_cancel_right₀ R hw.ne']
    linarith only [hh]
  apply of_outer
  have hh := norm_restricted_le_of_exponentialWeight ψ measurableSet_closedBall.compl he
    (p.step.R f)
  rw [neg_zero,Real.exp_zero,one_mul] at hh
  exact (hh.trans (ht x (R*w) f)).trans
    (mul_le_mul hT (norm_exponentialWeight_source_le ψ hc f hf) (norm_nonneg _) hM)

def Travels (U : UnitTorusOperator) (w : ℝ) : Prop :=
  ∀ (x : UnitTorus) (D : ℝ) (u : UnitTorusL2), Inside u x D → Inside (U u) x (D+w)

theorem close_state (hw : 0 < w) (hu : w ≤ 1) (hk : 0 ≤ κ)
    (ht : p.Transfer w κ) (hT : 2/δ*w^2 ≤ M) (hM : 1 ≤ M)
    (hU : ‖p.U‖ ≤ M) (hR : ‖p.step.R‖ ≤ M) (hp : Travels p.U w)
    (hf : ‖f‖ ≤ M) (hf' : ‖Decay.weight (screeningDistanceWeight x w κ) f‖ ≤ M)
    (hD : D ≤ R) {L : ℝ} (hd : -(2*κ/3)*D ≤ -L)
    (hr : 1+κ*(1+2*Real.pi*(D+1))-(2*κ/3)*R ≤ -L) :
    Close (p.state f) x (R*w) (3*M^3*Real.exp (-L)) := by
  have hm := zero_le_one.trans hM
  let ε := Real.exp (-L)
  have hε : 0 < ε := Real.exp_pos _
  obtain ⟨f₁,hf₁,h₁,h₂⟩ := close_source hw hu hk D hf'
  have he := hp _ _ _ hf₁
  rw [show D*w+w = (D+1)*w by ring] at he
  obtain ⟨g,hg,_,hg'⟩ := transfer_core hw hu hk ht hT hm he R
  have hi : Inside (f₁-g) x (R*w) := by
    rw [sub_eq_add_neg,← neg_one_smul ℂ g]
    exact (hf₁.mono (mul_le_mul_of_nonneg_right hD hw.le)).add (hg.smul _)
  apply close_of_inside hi
  have h₃ : ‖f-f₁‖ ≤ ε*M := h₂.trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hd) hm)
  have h₄ : ‖p.step.R (p.U f₁)-g‖ ≤ M*(ε*(M*M)) := by
    exact hg'.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (Real.exp_le_exp.mpr hr) ((p.U.le_opNorm _).trans
        (mul_le_mul hU (h₁.trans hf) (norm_nonneg _) hm)) (norm_nonneg _) hε.le) hm)
  have h₅ : ‖p.step.R (p.U (f-f₁))‖ ≤ M*(M*(ε*M)) :=
    (p.step.R.le_opNorm _).trans (mul_le_mul hR ((p.U.le_opNorm _).trans
      (mul_le_mul hU h₃ (norm_nonneg _) hm)) (norm_nonneg _) hm)
  rw [Medium.state,show f-p.step.R (p.U f)-(f₁-g) =
    (f-f₁)-p.step.R (p.U (f-f₁))-(p.step.R (p.U f₁)-g) by rw [map_sub,map_sub]; abel]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add h₃ h₅)) h₄).trans ?_)
  have hl := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hM) (mul_nonneg hε.le hm)
  unfold ε at *
  linarith only [hl]


theorem Inside.disjoint {y : UnitTorus} (hf : Inside f x R) (hg : Inside g y D)
    (h : R+D < dist x y) : ⟪f,g⟫_ℂ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hf,hg] with z hz hz'
  rw [Pi.zero_apply]
  by_cases hh : dist z x ≤ R
  · have hh' : D < dist z y := by
      linarith only [hh,h,dist_triangle x z y,dist_comm z x]
    rw [hz' (not_le.mpr hh'),inner_zero_right]
  · rw [hz hh,inner_zero_left]

theorem far_pair (hM : 0 ≤ M) (hU : ‖p.U‖ ≤ M) (hp : Travels p.U w)
    (hf : ‖p.state f‖ ≤ M) (hg : ‖g‖ ≤ M)
    {y : UnitTorus} (hv : Close (p.state f) x R E) (hu : Close g y R E)
    (h : R+w+R < dist x y) : ‖⟪f,p.effective g⟫_ℂ‖ ≤ 2*M^2*E := by
  obtain ⟨v,hv,hv',hv''⟩ := hv
  obtain ⟨u,hu,_,hu''⟩ := hu
  have he := (hp x R v hv).disjoint hu h
  have hl : ‖⟪p.U (p.state f-v),g⟫_ℂ‖ ≤ M*E*M := (norm_inner_le_norm _ _).trans
    (mul_le_mul ((p.U.le_opNorm _).trans (mul_le_mul hU hv'' (norm_nonneg _) hM))
      hg (norm_nonneg _) (mul_nonneg hM ((norm_nonneg _).trans hv'')))
  have hr : ‖⟪p.U v,g-u⟫_ℂ‖ ≤ M*M*E := (norm_inner_le_norm _ _).trans
    (mul_le_mul ((p.U.le_opNorm _).trans (mul_le_mul hU (hv'.trans hf) (norm_nonneg _) hM))
      hu'' (norm_nonneg _) (mul_nonneg hM hM))
  rw [← p.symm_eff,p.act,inner_neg_left,norm_neg]
  have hid : ⟪p.U (p.state f),g⟫_ℂ = ⟪p.U (p.state f-v),g⟫_ℂ + ⟪p.U v,g-u⟫_ℂ := by
    rw [map_sub,inner_sub_left,inner_sub_right,he,sub_zero,sub_add_cancel]
  rw [hid]
  exact (norm_add_le _ _).trans ((add_le_add hl hr).trans_eq (by ring))

theorem local_pair {q : Medium a d (w^2) δ} (hM : 0 ≤ M)
    (hU : ‖p.U‖ ≤ M) (hV : ‖q.U‖ ≤ M) (u : UnitTorusDomain) (hg : ‖q.state g‖ ≤ M)
    (hu : Close (p.state u) x R E)
    (he : ∀ v, Inside v x R → p.U v = q.U v) :
    ‖⟪(u:UnitTorusL2),p.effective g⟫_ℂ - ⟪(u:UnitTorusL2),q.effective g⟫_ℂ‖ ≤ 2*M^2*E := by
  obtain ⟨v,hv,_,hv'⟩ := hu
  have hh : (p.U-q.U) (p.state u) = (p.U-q.U) (p.state u-v) := by
    rw [map_sub (p.U-q.U),ContinuousLinearMap.sub_apply _ _ v,he v hv,sub_self,sub_zero]
  have hv₀ := (norm_nonneg _).trans hv'
  have hl := ((p.U-q.U).le_opNorm (p.state u-v)).trans
    (mul_le_mul ((norm_sub_le _ _).trans (add_le_add hU hV)) hv' (norm_nonneg _) (by positivity))
  rw [p.difference q u g,norm_neg,hh]
  exact (norm_inner_le_norm _ _).trans
    ((mul_le_mul hl hg (norm_nonneg _) (by positivity)).trans_eq (by ring))

end Critical.Shield.Alarm
