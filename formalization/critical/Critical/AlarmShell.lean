import Critical.AlarmTail
import Critical.DecayMatrixCost

/-! From a localized source to a Dirichlet compression with a fixed
multiple of the source radius. The weight is the same on both terms of
a polarized pair of sources. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 2200

open Readout Modes Decay

variable {δ B : ℝ} {a : RealAxis.HeatSymbol} {d : Kinetic}

variable {w κ γ M R : ℝ} {x y : UnitTorus}

def Medium.Localize (p : Medium a d (w^2) δ) (κ : ℝ) : Prop :=
  ∀ (x : UnitTorus) (R : ℝ) (f : UnitTorusL2) {ε : ℝ},
    2*‖Decay.weight (shell x w κ R) f‖^2/δ ≤ ε →
    Local.Ritz a (d.D + p.U.toLinearMap.comp UnitTorusDomain.subtype)
      (w^2) ε (testing R x) Set.univ f

private theorem guard_slope {A β U : ℝ} (hd : 0 < δ) (hA : 0 ≤ A) (hβ : 0 < β)
    (hu : 0 ≤ U) : ∃ κ : ℝ, 0 < κ ∧ 4*A*κ ≤ min β 1 ∧ (A*κ)^2*U ≤ δ/2 := by
  let c := min β 1 / (4*A+1)
  let d := Real.sqrt (δ/(2*(A^2*U+1)))
  let κ := min c d
  have hc : 0 < c := by unfold c; positivity
  have hs : 0 < d := by unfold d; positivity
  have hk : 0 < κ := lt_min hc hs
  have he : κ*(4*A+1) ≤ min β 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_left c d)
  have hl := pow_le_pow_left₀ hk.le (min_le_right c d) 2
  rw [show d^2 = δ/(2*(A^2*U+1)) from Real.sq_sqrt (by positivity)] at hl
  have hm := (le_div_iff₀ (by positivity)).mp hl
  exact ⟨κ,hk,by linarith only [he,hk],by nlinarith only [hm,sq_nonneg κ]⟩


theorem matrix_localize (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
        (p : Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ),
        Prepared p.U w B → p.Localize κ := by
  obtain ⟨A,hA,hg⟩ := shell_gauge
  obtain ⟨b,M,hb,hM,he⟩ := matrix_cost
  obtain ⟨κ,hκ,h₁,h₂⟩ := guard_slope hd hA hb (by positivity : 0 ≤ 6+B+M)
  refine ⟨κ,hκ,?_⟩
  intro w hw hu hπ G hG p hv z R u ε heps
  let k := A*κ/w
  let ψ := shell z w κ R
  let a := matrixHeat G hG
  let T := (matrixKinetic G hG).D + p.U.toLinearMap.comp UnitTorusDomain.subtype
  have hψ : Gauge ψ k := hg z hw hκ.le R
  have hh : 4*k*w ≤ min b 1 := by
    rw [show 4*k*w = 4*A*κ by unfold k; field_simp; ring]
    exact h₁
  have hid := kinetic hG hψ.smooth hψ.nonneg hψ.jet
  have hc : Error T ψ (6*k^2+k^2*B) :=
    hid.add (hv hψ (hh.trans (min_le_right _ _))) p.symm (fun _ => rfl)
  have hs (x y : UnitTorusL2) :
      ⟪Screen.corr a (w^2) x,y⟫_ℂ = ⟪x,Screen.corr a (w^2) y⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,LocalAverage.corr_self]
  have h := hc.add (he hG hw hu hπ hψ (hh.trans (min_le_left _ _))) hs
    (Local.op_apply a T (w^2))
  have herr : Error (Local.op a T (w^2)) ψ (δ/2/w^2) := by
    apply h.mono
    rw [show 6*k^2+k^2*B+k^2*M = ((A*κ)^2*(6+B+M))/w^2 by unfold k; ring]
    exact div_le_div_of_nonneg_right h₂ (sq_nonneg _)
  exact Decay.ritz _ hd p.step.pos (shell_smooth z hw κ R)
    (fun x hx => shell_zero z hw hu hκ.le R x (lt_of_not_ge (fun hh =>
      hx (Metric.mem_closedBall.mpr hh)))) p.step.symm p.step.lower herr heps

private theorem cap_nonpos (s : ℝ) : cap s ≤ 0 := by
  rcases le_total s 0 with h|h
  · exact mul_nonpos_of_nonpos_of_nonneg h (Real.smoothTransition.nonneg _)
  · exact (cap_zero h).le

theorem shell_norm (x : UnitTorus) (w κ R : ℝ) (f : UnitTorusL2) :
    ‖Decay.weight (shell x w κ R) f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight (shell x w κ R)) f]
    with y hy
  rw [Decay.weight,hy,norm_mul]
  change ‖(Real.exp (shell x w κ R y):ℂ)‖ * ‖f y‖ ≤ _
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (cap_nonpos _))

theorem shell_interior (hw : 0 < w) (hu : w ≤ 1) (hk : 0 < κ)
    (hR : 0 ≤ R) {z : UnitTorus} (hz : z ∈ testing (2*(R*w)) x) :
    shell x w κ (48*(R*w)) z ≤ 1+κ-κ*R := by
  have hh : dist z x ≤ 2*(R*w) := hz
  have he : screeningDistanceWeight x w κ z ≤ κ*(1+4*Real.pi*R) := by
    refine (screeningDistanceWeight_bounds x z hw hu hk.le).2.trans
      ((mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*Real.pi)) w)
      (by positivity : 0 ≤ κ/w)).trans_eq ?_)
    field_simp
    ring
  refine (cap_bound (screeningDistanceWeight x w κ z - (2*κ/3)*(48*(R*w)/w))).trans ?_
  rw [show 48*(R*w)/w = 48*R by field_simp; ring]
  linarith only [he,mul_le_mul_of_nonneg_right Real.pi_le_four (mul_nonneg hk.le hR),
    mul_nonneg hk.le hR]

theorem Close.shell_bound {f : UnitTorusL2} (hw : 0 < w) (hu : w ≤ 1) (hk : 0 < κ)
    (hR : 0 ≤ R) (hy : dist x y ≤ R*w) (hf : ‖f‖ ≤ M)
    (h : Close f y (R*w) (M*Real.exp (-(γ*R)))) :
    ‖Decay.weight (shell x w κ (48*(R*w))) f‖ ≤
      (Real.exp (1+κ)+1)*M*Real.exp (-(min κ γ*R)) := by
  obtain ⟨g,hg,hg',he⟩ := h
  have hh : Inside g x (2*(R*w)) := by
    filter_upwards [hg] with z hz hn
    apply hz
    intro hy'
    apply hn
    change dist z y ≤ R*w at hy'
    change dist z x ≤ 2*(R*w)
    linarith only [hy',hy,dist_comm x y,dist_triangle z y x]
  let ψ := shell x w κ (48*(R*w))
  have hs : ∀ z ∈ testing (2*(R*w)) x, ψ z ≤ 1+κ-κ*R := fun _ hz =>
    shell_interior hw hu hk hR hz
  have h₁ := (norm_exponentialWeight_source_le ψ hs g hh).trans
    (mul_le_mul_of_nonneg_left (hg'.trans hf) (Real.exp_pos _).le)
  have h₂ : ‖Decay.weight ψ (f-g)‖ ≤ M*Real.exp (-(γ*R)) :=
    (shell_norm _ _ _ _ _).trans he
  have hM := (norm_nonneg _).trans hf
  have h₃ : Real.exp (1+κ-κ*R)*M ≤ Real.exp (1+κ-(min κ γ)*R)*M :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hR) _)) hM
  have h₄ : M*Real.exp (-(γ*R)) ≤ M*Real.exp (-(min κ γ*R)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hR))) hM
  have hid : Decay.weight ψ f = Decay.weight ψ g + Decay.weight ψ (f-g) := by
    rw [map_sub]
    abel
  rw [hid]
  refine (norm_add_le _ _).trans ((add_le_add (h₁.trans h₃) (h₂.trans h₄)).trans_eq ?_)
  rw [sub_eq_add_neg,Real.exp_add]
  ring

end Critical.Shield.Alarm

