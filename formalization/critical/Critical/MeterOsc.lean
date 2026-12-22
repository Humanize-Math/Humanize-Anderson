import Critical.MeterMixed

/-! Continuity in time of a family of fixed-reference measurements,
with respect to the Lipschitz seminorm in the physical data. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open RealAxis.HeatSymbol

def factor (y : ℝ) : ℝ := (Shot.refValue y ^ 2)⁻¹

def osc (β x y : ℝ) : ℝ :=
  ‖e₀‖^2 * (factor x * (2*(1/(β/2))*‖Screen.iso.L (-y) - Screen.iso.L (-x)‖) +
    |factor x-factor y|)

private theorem time_move (x y : ℝ) :
    ‖Screen.iso.L (-y) - Screen.iso.L (-x)‖ ≤
      (4 / min (time (-x)) (time (-y)) ^ 2)*|time (-y) - time (-x)| := by
  have he (u : ℝ) : Screen.iso.L (-u) = Screen.corr Screen.iso (time (-u)) := by
    rw [time, Screen.corr_radius _ (Real.exp_pos _), Real.log_exp,neg_neg]
  rw [he x,he y]
  rcases le_total (time (-x)) (time (-y)) with h|h
  · rw [min_eq_left h,abs_of_nonneg (sub_nonneg.mpr h),norm_sub_rev]
    exact Screen.corr_norm_sub_le _ (time_pos _) h
  rw [min_eq_right h,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
  exact Screen.corr_norm_sub_le _ (time_pos _) h

theorem osc_tendsto (β : ℝ) {a : ℝ} :
    Tendsto (fun p : ℝ × ℝ => osc β p.1 p.2) (𝓝 (a,a)) (𝓝 0) := by
  have hf : Continuous factor := by
    have hc : Continuous Shot.refValue := by
      unfold Shot.refValue cutoffGreenSymbol time freeHeatSymbol
      fun_prop
    exact (hc.pow 2).inv₀ (fun x => (sq_pos_of_pos (Shot.ref_pos x)).ne')
  have ht : Continuous time := by unfold time; fun_prop
  have h₁ : Continuous (fun p : ℝ × ℝ =>
      (4 / min (time (-p.1)) (time (-p.2)) ^ 2)*|time (-p.2) - time (-p.1)|) := by
    have hh (p : ℝ × ℝ) : min (time (-p.1)) (time (-p.2)) ^ 2 ≠ 0 :=
      (sq_pos_of_pos (lt_min (time_pos _) (time_pos _))).ne'
    exact ((continuous_const.div (by fun_prop) hh).mul (by fun_prop))
  have he : Tendsto (fun p : ℝ × ℝ => ‖Screen.iso.L (-p.2) - Screen.iso.L (-p.1)‖)
      (𝓝 (a,a)) (𝓝 0) := by
    have h₀ := h₁.tendsto (a,a)
    simp only [sub_self,abs_zero,mul_zero] at h₀
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₀
      (fun p => norm_nonneg _) (fun p => time_move p.1 p.2)
  have h₂ := (hf.comp continuous_fst).tendsto (a,a)
  have h₃ := (hf.comp continuous_snd).tendsto (a,a)
  simpa only [osc,Function.comp_apply,sub_self,mul_zero,abs_zero,zero_add] using
    (tendsto_const_nhds (x := ‖e₀‖^2)).mul
      ((h₂.mul ((tendsto_const_nhds (x := 2*(1/(β/2)))).mul he)).add (h₂.sub h₃).abs)

private theorem osc_nonneg {x y : ℝ} (hb : 0 < β) : 0 ≤ osc β x y := by
  unfold osc factor
  positivity

private theorem cmp {Q U V T : UnitTorusOperator} {D x y : ℝ}
    (hd : ‖V-T‖ ≤ D) (hm : ‖(Q-U)-(V-T)‖ ≤
      2*(1/(β/2))*‖Screen.iso.L (-y) - Screen.iso.L (-x)‖*D) :
    |(((⟪e₀,Q e₀⟫_ℂ).re - Shot.refValue x) / Shot.refValue x ^ 2 -
      ((⟪e₀,U e₀⟫_ℂ).re - Shot.refValue x) / Shot.refValue x ^ 2) -
      (((⟪e₀,V e₀⟫_ℂ).re - Shot.refValue y) / Shot.refValue y ^ 2 -
      ((⟪e₀,T e₀⟫_ℂ).re - Shot.refValue y) / Shot.refValue y ^ 2)| ≤ osc β x y * D := by
  let F (A : UnitTorusOperator) := (⟪e₀,A e₀⟫_ℂ).re
  have hf (A B : UnitTorusOperator) : F (A-B) = F A-F B := by
    simp only [F,ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re]
  have entry (A : UnitTorusOperator) : |F A| ≤ ‖e₀‖^2*‖A‖ := by
    refine ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)))).trans_eq ?_
    ring
  have he : 0 ≤ factor x := inv_nonneg.mpr (sq_nonneg _)
  have hx := (entry ((Q-U)-(V-T))).trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  have hy := (entry (V-T)).trans (mul_le_mul_of_nonneg_left hd (sq_nonneg _))
  rw [← sub_div,← sub_div,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,
    div_eq_mul_inv,div_eq_mul_inv]
  change |(F Q-F U)*factor x - (F V-F T)*factor y| ≤ _
  rw [show (F Q-F U)*factor x - (F V-F T)*factor y =
    factor x*F ((Q-U)-(V-T)) + (factor x-factor y)*F (V-T) by simp only [hf]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg he]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx he)
    (mul_le_mul_of_nonneg_left hy (abs_nonneg _))).trans_eq (by unfold osc; ring)

theorem view_mixed (s : Gauge W φ m B A) (hj : j ≤ s.grid.k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x y : ℝ}, s.Shot x → s.Shot y → x ≤ 0 → y ≤ 0 →
      s.grid.firstFace x = j → s.grid.firstFace y = j →
      ∀ {w u : Input}, s.Room w → s.Room u →
        |(s.view x w - s.view x u) - (s.view y w - s.view y u)| ≤
          osc β x y * C * dist w u := by
  obtain ⟨C,hC,hh⟩ := response_uniform s hj
  refine ⟨C,hC,?_⟩
  intro x y p r hx hy h₁ h₂ w u h g
  obtain ⟨D,hi,hd,hv⟩ := hh h g
  have hi₁ : Integrable (fun z => p.sample w z - p.sample u z) ν₀ := (p.finite w).sub (p.finite u)
  have hi₂ : Integrable (fun z => r.sample w z - r.sample u z) ν₀ := (r.finite w).sub (r.finite u)
  rw [p.average h,p.average g,r.average h,r.average g,
    ← integral_sub (p.finite _) (p.finite _),← integral_sub (r.finite _) (r.finite _),
    ← integral_sub hi₁ hi₂,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.const_mul (osc β x y))
    (.of_forall fun z => ?_)).trans ?_
  swap
  · rw [integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hd (osc_nonneg q.beta)
  rw [Real.norm_eq_abs,p.value h,p.value g,r.value h,r.value g]
  have hp₂ : x ∈ s.grid.arc j := h₁ ▸ p.arc
  have hr₂ : y ∈ s.grid.arc j := h₂ ▸ r.arc
  have hc {v : Input} (k : s.Room v) {a : ℝ} (f : s.Shot a)
      (hf : s.grid.firstFace a = j) (ht : a ∈ s.grid.arc j) :
      k.contact f.bound f.arc = k.contact hj ht := by
    clear h₁ h₂
    subst j
    rfl
  rw [hc h p h₁ hp₂,hc g p h₁ hp₂,hc h r h₂ hr₂,hc g r h₂ hr₂]
  apply cmp (hv z hy hr₂)
  have hq := (h.contact hj hp₂).fixed_spec h.near q.short z
  have ht := (g.contact hj hr₂).fixed_spec g.near q.short z
  exact mixed_norm (H := (h.stage j).A (restore W z)) (F := (g.stage j).A (restore W z))
    hq.1 ((h.contact hj hr₂).fixed_spec h.near q.short z).1
    ((g.contact hj hp₂).fixed_spec g.near q.short z).1 ht.1
    (hq.2.trans (div_le_div_of_nonneg_right (under hx) (half_pos q.beta).le))
    (ht.2.trans (div_le_div_of_nonneg_right (under hy) (half_pos q.beta).le))
    (hv z hx hp₂) (hv z hy hr₂)

end Gauge
end Critical.Shield.Method.Vary
