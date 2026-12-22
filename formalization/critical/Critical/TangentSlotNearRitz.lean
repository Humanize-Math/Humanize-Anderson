import Critical.AlarmSlot
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout Decay
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000
variable {a : RealAxis.HeatSymbol} {d : Kinetic} {s w δ κ E R : ℝ} {S : Set UnitTorus}
  {A H : Hamiltonian} {f : UnitTorusL2}

namespace Stage

private theorem close_to_trial (p : Stage a A s δ) (hd : 0 < δ) (hE : 0 ≤ E)
    {g : UnitTorusDomain}
    (h : (⟪f,p.R f⟫_ℂ).re ≤ Local.trial a A s f g + δ*E^2*s) :
    ‖(g:UnitTorusL2)-p.R f‖ ≤ s*E := by
  refine le_of_sq_le_sq ?_ (mul_nonneg p.pos.le hE)
  apply le_of_mul_le_mul_left _ (div_pos hd p.pos)
  have he : δ/s*(s*E)^2 = δ*E^2*s := by
    have := p.pos
    field_simp
    ring
  rw [he]
  unfold Local.trial at h
  linarith only [h,p.square f g]

private theorem shared_trial (p : Stage a A s δ) (q : Stage a H s δ)
    (hd : 0 < δ) (hE : 0 ≤ E)
    (h : Local.Ritz a A s (δ*E^2) S Set.univ f)
    (he : ∀ u, Screen.Supported u S → A u = H u)
    (hr : (⟪f,q.R f⟫_ℂ).re ≤ (⟪f,p.R f⟫_ℂ).re) :
    ‖p.R f-q.R f‖ ≤ 2*(s*E) := by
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
  have ht : Local.trial a A s f g = Local.trial a H s f g := by
    unfold Local.trial Screen.level Screen.form
    rw [he g hg]
  have h₂ := hr.trans h₁
  rw [ht] at h₂
  rw [two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (g:UnitTorusL2) _).trans
    (add_le_add ?_ (q.close_to_trial hd hE h₂))
  rw [norm_sub_rev]
  exact p.close_to_trial hd hE h₁

/-- Two localized forms that agree on a ball give close full responses in
L², with no bound on the size of the potential outside that ball. -/
theorem twin_response (p : Stage a A s δ) (q : Stage a H s δ)
    (hd : 0 < δ) (hE : 0 ≤ E)
    (h : Local.Ritz a A s (δ*E^2) S Set.univ f)
    (h' : Local.Ritz a H s (δ*E^2) S Set.univ f)
    (he : ∀ u, Screen.Supported u S → A u = H u) :
    ‖p.R f-q.R f‖ ≤ 2*(s*E) := by
  rcases le_total (⟪f,q.R f⟫_ℂ).re (⟪f,p.R f⟫_ℂ).re with h₁|h₁
  · exact p.shared_trial q hd hE h he h₁
  rw [norm_sub_rev]
  exact q.shared_trial p hd hE h' (fun u hu => (he u hu).symm) h₁

end Stage

theorem Medium.Localize.twin {p q : Medium a d (w^2) δ} (hp : p.Localize κ)
    (hq : q.Localize κ) (hd : 0 < δ) {x : UnitTorus}
    (hf : ‖Decay.weight (shell x w κ R) f‖ ≤ E)
    (he : ∀ u : UnitTorusDomain, Screen.Supported u (testing R x) →
      p.U (u:UnitTorusL2) = q.U (u:UnitTorusL2)) :
    ‖p.step.R f - q.step.R f‖ ≤ 2*(w^2*(2*E/δ)) := by
  have hE := (norm_nonneg _).trans hf
  have h : 2*‖Decay.weight (shell x w κ R) f‖^2/δ ≤ δ*(2*E/δ)^2 := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hf 2) (by norm_num : (0:ℝ) ≤ 2)) hd.le).trans ?_
    rw [div_pow, ← mul_div_assoc, sq δ, mul_div_mul_left _ _ hd.ne']
    exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg E]) hd.le
  refine p.step.twin_response q.step hd (by positivity) (hp x R f h) (hq x R f h) ?_
  intro u hu
  exact congrArg (d.D u + ·) (he u hu)

end Critical.Shield.Alarm
