import Critical.AlarmMassState
import Critical.AlarmTapeCost

/-! The two-medium comparison on one cell, including the measurable
dependence of the two states on the whole tape. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Decay Modes Set
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 890000

variable {w δ κ M K R : ℝ} {a : RealAxis.HeatSymbol} {d : Kinetic}
    {p q p' q' : Medium a d (w^2) δ} {x : UnitTorus}
    {Z : Type} [MeasurableSpace Z]

def face (p q : Medium a d (w^2) δ) :=
  -(⟪(p.U-q.U) (p.state unitVector),q.state unitVector⟫_ℂ).re

theorem state_measurable (b : Sample Z) (p : Z → Medium a d (w^2) δ)
    (hd : b.ref = d) (he : ∀ z, (p z).U = b.V z) :
    Measurable (fun z => (p z).state unitVector) := by
  let R (z : Z) := (p z).step.R
  have hr : Measurable R := b.inverse_measurable (Screen.corr a (w^2))
    (fun z => snapshot_inverse b (p z) hd (he z))
  simp only [Medium.state,he]
  exact measurable_const.sub (measurable_operator_apply_random R
    (fun u => hr.apply_continuousLinearMap u) (b.meas _))

theorem impact_measurable (b : Cover w) (i : Fin b.n)
    (l k : Sample Z) (p q : Z → Medium a d (w^2) δ)
    (hl : l.ref = d) (hk : k.ref = d) (hp : ∀ z, (p z).U = l.V z)
    (hq : ∀ z, (q z).U = k.V z) :
    Measurable (fun z => impact b i (p z) (q z)) := by
  have hu := (slice_continuous b i).measurable.comp (state_measurable k q hk hq)
  have he := (measurable_operator_apply_random l.V l.meas hu).sub
    (measurable_operator_apply_random k.V k.meas hu)
  have h₀ : Continuous (fun z : UnitTorusL2 × UnitTorusL2 => (⟪z.1,z.2⟫_ℂ).re) :=
    Complex.continuous_re.comp (continuous_fst.inner continuous_snd)
  simp only [impact,incoming,hp,hq,ContinuousLinearMap.sub_apply]
  exact (h₀.measurable.comp (he.prodMk (state_measurable l p hl hp))).neg.div_const _

def insertionError (δ κ M K : ℝ) :=
  2*M*stateCost δ κ * ((remote δ κ 1+remote δ κ 2)*((K+K)*(1+K/δ)))

theorem insertionError_nonneg (hd : 0 < δ) (hm : 0 ≤ M) (hK : 0 ≤ K) (κ : ℝ) :
    0 ≤ insertionError δ κ M K := by
  have h₁ := remote_nonneg hd κ 1
  have h₂ := remote_nonneg hd κ 2
  have h₃ := stateCost_nonneg hd κ
  unfold insertionError
  positivity

theorem impact_comparison (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < δ) (hk : 0 < κ)
    (b : Cover w) (i : Fin b.n)
    (hi : Impact b i p q M (stateCost δ κ)) (hi' : Impact b i p' q' M (stateCost δ κ))
    (ht : p.Transfer w κ) (ht' : q.Transfer w κ)
    (hp : ‖p.U‖ ≤ K) (hp' : ‖p'.U‖ ≤ K) (hq : ‖q.U‖ ≤ K) (hq' : ‖q'.U‖ ≤ K)
    (hR : w ≤ R/2)
    (ha : ∀ v, Inside v (b.center i) (R/2) → p.U v = p'.U v)
    (ha' : ∀ v, Inside v (b.center i) (R/2) → q.U v = q'.U v) :
    |impact b i p q-impact b i p' q'| ≤
      insertionError δ κ M K * Real.exp (-(κ/6)*(R/w)) := by
  let H := (K+K)*(1+K/δ)
  let E := (remote δ κ 1+remote δ κ 2)*H*Real.exp (-(κ/6)*(R/w))
  have hK := (norm_nonneg _).trans hp
  have h₁ := remote_nonneg hd κ 1
  have h₂ := remote_nonneg hd κ 2
  have hH : 0 ≤ H := by unfold H; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have hl (C) (hC : remote δ κ C ≤ remote δ κ 1+remote δ κ 2) :
      w^2 * remote δ κ C * Real.exp (-(κ/3)*(R/2/w))*H ≤ w^2*E := by
    rw [show -(κ/3)*(R/2/w) = -(κ/6)*(R/w) by ring]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hC (sq_nonneg _)) (Real.exp_pos _).le) hH).trans_eq
      (by unfold E; ring)
  refine (hi.compare hi' hE ?_ ?_ ?_).trans_eq (by unfold insertionError E H; ring)
  · intro u hv
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,ha u (hv.mono hR),
      ha' u (hv.mono hR)]
  · have hh := state_difference hw hu hd hk ht' b hq hq' ha' 1
    rw [one_mul] at hh
    exact (slice_ball b i _).trans (hh.trans (hl 1 (le_add_of_nonneg_right h₂)))
  · exact (state_difference hw hu hd hk ht b hp hp' ha 2).trans
      (hl 2 (le_add_of_nonneg_left h₁))

end Critical.Shield.Alarm.Mass
