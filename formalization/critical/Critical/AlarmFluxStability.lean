import Critical.JointOffSnapshots

/-! Local stability of the screened inverse in L². Select a restricted
trial for the larger of the two variational scores. The same trial
controls the squared distance to each of the full-space solutions. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Decay Collar

variable {a : RealAxis.HeatSymbol} {d : Kinetic} {t w δ R κ C γ D H c : ℝ} {ht : 0 < t}
  {x y z : UnitTorus} {j : ℕ}

section
variable {A B : Hamiltonian} {s ε U V : ℝ} {f : UnitTorusL2} {S : Set UnitTorus}

private theorem choose_trial (p : Stage a A s δ) (hd : 0 < δ)
    (h : Local.Ritz a A s (δ*U^2) S univ f) (hV : 2*s*‖f‖/δ ≤ V) :
    ∃ u : UnitTorusDomain, Screen.Supported u S ∧ ‖(u:UnitTorusL2)‖ ≤ V ∧
      (⟪f,p.R f⟫_ℂ).re ≤ Local.trial a A s f u + δ*U^2*s := by
  let v : UnitTorusDomain := ⟨p.R f,p.eqn.inDomain f⟩
  have hh : ∃ u, Screen.Supported u S ∧
      Local.trial a A s f v ≤ Local.trial a A s f u + δ*U^2*s := by
    rcases lt_or_ge 0 (Local.trial a A s f v) with hp|hp
    · exact h v (.of_forall fun _ h' => (h' trivial).elim) hp
    obtain ⟨u,hu,he⟩ := Local.zero a A s S f
    refine ⟨u,hu,hp.trans ?_⟩
    rw [← he,zero_add]
    exact mul_nonneg (mul_nonneg hd.le (sq_nonneg _)) p.pos.le
  rw [← p.attained]
  obtain ⟨u,hu,he⟩ := hh
  rcases lt_or_ge 0 (Local.trial a A s f u) with hp|hp
  · have lower : Screen.Lower a (Screen.form A) s (2*δ/2) := by simpa using p.lower
    refine ⟨u,hu,?_,he⟩
    refine (Local.norm_lt f p.pos (by positivity) lower hp).le.trans (le_trans ?_ hV)
    exact le_of_eq (by unfold Local.radius; field_simp; ring)
  · refine ⟨0,?_,?_,he.trans (add_le_add_right (hp.trans ?_) _)⟩
    · have h₀ : ⇑(0 : UnitTorusL2) =ᵐ[(volume : Measure UnitTorus)] 0 :=
        Lp.coeFn_zero ℂ 2 volume
      exact h₀.mono (fun _ hz _ => hz)
    · rw [Submodule.coe_zero,norm_zero]
      have := p.pos
      exact le_trans (by positivity) hV
    · simp [Local.trial,Screen.level,Screen.form]

private theorem ordered (p : Stage a A s δ) (d : Stage a B s δ) (hd : 0 < δ)
    (hU : 0 ≤ U) (hV : 2*s*‖f‖/δ ≤ V) (he : 0 ≤ ε)
    (hn : ε*V^2 ≤ δ*(s*U)^2)
    (h : Local.Ritz a A s (δ*U^2) S univ f)
    (hf : FormError A B s ε S)
    (ho : (⟪f,d.R f⟫_ℂ).re ≤ (⟪f,p.R f⟫_ℂ).re) :
    ‖p.R f - d.R f‖ ≤ 3*s*U := by
  obtain ⟨u,hu,hh,ht⟩ := choose_trial p hd h hV
  have hs := p.pos
  have hk := (hf.level a u hu).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hh 2) he).trans hn)
  have he' : Screen.level a (Screen.form B) s u - Screen.level a (Screen.form A) s u ≤
      δ*U^2*s := by
    rw [← neg_sub]
    refine le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_left (neg_le_abs _)
      hs.le).trans (hk.trans ?_)) hs
    exact le_of_eq (by ring)
  unfold Local.trial at ht
  have hp : ‖(u:UnitTorusL2) - p.R f‖ ≤ s*U := by
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ (div_pos hd hs)
    rw [show δ/s*(s*U)^2 = δ*U^2*s by field_simp; ring]
    linarith only [ht,p.square f u]
  have hq : ‖(u:UnitTorusL2) - d.R f‖ ≤ 2*s*U := by
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ (div_pos hd hs)
    rw [show δ/s*(2*s*U)^2 = 4*δ*U^2*s by field_simp; ring]
    linarith only [ht,he',ho,d.square f u,show 0 ≤ δ*U^2*s by positivity]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (u:UnitTorusL2) _).trans ?_
  rw [norm_sub_rev (p.R f)]
  linarith only [hp,hq]

theorem stable (p : Stage a A s δ) (d : Stage a B s δ) (hd : 0 < δ)
    (hU : 0 ≤ U) (hV : 2*s*‖f‖/δ ≤ V) (he : 0 ≤ ε)
    (hn : ε*V^2 ≤ δ*(s*U)^2)
    (h : Local.Ritz a A s (δ*U^2) S univ f)
    (h' : Local.Ritz a B s (δ*U^2) S univ f)
    (hf : FormError A B s ε S) :
    ‖p.R f - d.R f‖ ≤ 3*s*U := by
  rcases le_total (⟪f,d.R f⟫_ℂ).re (⟪f,p.R f⟫_ℂ).re with ho|ho
  · exact ordered p d hd hU hV he hn h hf ho
  · rw [norm_sub_rev]
    exact ordered d p hd hU hV he hn h' hf.symm ho

end
end Critical.Shield.Alarm.OffBall.Source.Mark

