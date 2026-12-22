import Critical.TangentSlotNearRitz
import Critical.AlarmResponseLimit
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout Decay
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance annulusTwinRitzFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000
variable {a : RealAxis.HeatSymbol} {d : Kinetic} {s w δ κ E R : ℝ} {S : Set UnitTorus}
  {A H : Hamiltonian} {f : UnitTorusL2}

namespace Stage


private theorem localized_trial (p : Stage a A s δ) (hd : 0 < δ) (hE : 0 ≤ E)
    (h : Local.Ritz a A s (δ*E^2) S Set.univ f) :
    ∃ v, Screen.Supported v S ∧ ‖(v:UnitTorusL2)-p.R f‖ ≤ s*E ∧
      (⟪f,p.R f⟫_ℂ).re ≤ Local.trial a A s f v + δ*E^2*s := by
  let u : UnitTorusDomain := ⟨p.R f,p.eqn.inDomain f⟩
  have hv : ∃ v, Screen.Supported v S ∧
      (⟪f,p.R f⟫_ℂ).re ≤ Local.trial a A s f v + δ*E^2*s := by
    rw [← p.attained]
    by_cases hz : 0 < Local.trial a A s f u
    · exact h u (.of_forall fun _ h' => (h' trivial).elim) hz
    obtain ⟨v,hv,he'⟩ := Local.zero a A s S f
    refine ⟨v,hv,(le_of_not_gt hz).trans ?_⟩
    rw [← he',zero_add]
    exact mul_nonneg (mul_nonneg hd.le (sq_nonneg _)) p.pos.le
  obtain ⟨g,hg,h₁⟩ := hv
  refine ⟨g,hg,?_,h₁⟩
  refine le_of_sq_le_sq ?_ (mul_nonneg p.pos.le hE)
  apply le_of_mul_le_mul_left _ (div_pos hd p.pos)
  have he : δ/s*(s*E)^2 = δ*E^2*s := by
    have := p.pos
    field_simp
    ring
  rw [he]
  unfold Local.trial at h₁
  linarith only [h₁,p.square f g]

private theorem residual_distance {x y : ℝ} (hd : 0 < δ) (hs : 0 < s) (hE : 0 ≤ E)
    (h : δ/s*x^2 + δ/s*y^2 ≤ 2*(δ*E^2*s) + (2*(δ*E))*(x+s*E)) :
    x ≤ 4*(s*E) := by
  have hh := mul_le_mul_of_nonneg_left h hs.le
  rw [mul_add,← mul_assoc,← mul_assoc s _ (y^2),show s*(δ/s) = δ by field_simp] at hh
  have he : x^2+y^2 ≤ 4*(s*E)^2 + 2*(s*E)*x := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [hh]
  by_contra! h'
  have hu : 0 ≤ s*E := mul_nonneg hs.le hE
  have hx : 0 < x + 2*(s*E) := by linarith only [h',hu]
  nlinarith only [he,sq_nonneg y,sq_nonneg (s*E),mul_pos (sub_pos.mpr h') hx]

private theorem residual_trials (p : Stage a A s δ) (q : Stage a H s δ)
    {u v : UnitTorusDomain} (hu : ‖A u - H u‖ ≤ δ*E) (hv : ‖A v - H v‖ ≤ δ*E) :
    Local.trial a A s f u + Local.trial a H s f v ≤
      Local.trial a H s f u + Local.trial a A s f v +
        (2*(δ*E))*‖(u:UnitTorusL2)-(v:UnitTorusL2)‖ := by
  let e := (u:UnitTorusL2)-(v:UnitTorusL2)
  have h₁ : (⟪H u - A u,e⟫_ℂ).re ≤ δ*E*‖e‖ := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [norm_sub_rev (H u)]
    exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  have h₂ : (⟪e,H v - A v⟫_ℂ).re ≤ δ*E*‖e‖ := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [norm_sub_rev (H v),mul_comm]
    exact mul_le_mul_of_nonneg_right hv (norm_nonneg _)
  unfold e at h₁ h₂
  rw [inner_sub_left,inner_sub_right,inner_sub_right,Complex.sub_re,
    Complex.sub_re,Complex.sub_re,p.symm u v,q.symm u v] at h₁
  rw [inner_sub_right,inner_sub_left,inner_sub_left,Complex.sub_re,
    Complex.sub_re,Complex.sub_re,← p.symm v v,← q.symm v v] at h₂
  unfold Local.trial Screen.level Screen.form
  simp only [← p.symm,← q.symm] at *
  linarith only [h₁,h₂]

/-- Comparison with an error on the localized trial vectors. Both
variational inequalities are used, so the residual enters linearly. -/
theorem twin_residual {ε : ℝ} (p : Stage a A s δ) (q : Stage a H s δ)
    (hd : 0 < δ) (hε : 0 ≤ ε) (hE : ε ≤ E)
    (h : Local.Ritz a A s (δ*ε^2) S Set.univ f)
    (h' : Local.Ritz a H s (δ*ε^2) S Set.univ f)
    (he : ∀ u, Screen.Supported u S → ‖(u:UnitTorusL2)-p.R f‖ ≤ s*ε →
      ‖A u-H u‖ ≤ δ*E)
    (he' : ∀ v, Screen.Supported v S → ‖(v:UnitTorusL2)-q.R f‖ ≤ s*ε →
      ‖A v-H v‖ ≤ δ*E) :
    ‖p.R f-q.R f‖ ≤ 5*(s*E) := by
  obtain ⟨u,hu,hu',hu''⟩ := p.localized_trial hd hε h
  obtain ⟨v,hv,hv',hv''⟩ := q.localized_trial hd hε h'
  have hE' := hε.trans hE
  have hs := mul_le_mul_of_nonneg_left hE p.pos.le
  have he₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε hE 2) hd.le) p.pos.le
  have ht := p.residual_trials (f:=f) q (he _ hu hu') (he' _ hv hv')
  have hd' : ‖(u:UnitTorusL2)-(v:UnitTorusL2)‖ ≤ ‖(u:UnitTorusL2)-q.R f‖+s*E := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (q.R f) _).trans (add_le_add le_rfl ?_)
    rw [norm_sub_rev]
    exact hv'.trans hs
  have hh := ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd' (by positivity)))
  have hb : ‖(u:UnitTorusL2)-q.R f‖ ≤ 4*(s*E) := by
    apply residual_distance (y:=‖(v:UnitTorusL2)-p.R f‖) hd p.pos (hε.trans hE)
    unfold Local.trial at hh hu'' hv''
    linarith only [hh,hu'',hv'',p.square f v,q.square f u,he₁]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (u:UnitTorusL2) _).trans ?_
  rw [norm_sub_rev (p.R f)]
  linarith only [hu',hb,hs]

end Stage
end Critical.Shield.Alarm
