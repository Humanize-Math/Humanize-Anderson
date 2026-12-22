import PaperAlignment.PhysicalVariation

/-! Compact extension, two-sided point tests and variation in the paper
coordinates. All measurements use exactly the same field. -/
noncomputable section
namespace Critical.Trajectory.Sensors
open Filter Set Topology Lifts
open scoped ENNReal ContDiff
set_option maxHeartbeats 590000
variable (s : Sensors Body) {D : Set StripPoint} {V : ℝ}

theorem floor_positive (hD : IsCompact D) (hg : ∀ p ∈ D, 0 < p.2.1.2.1) :
    ∃ δ > 0, ∀ p ∈ D, 2*δ ≤ p.2.1.2.1^2 := by
  rcases D.eq_empty_or_nonempty with h|h
  · exact ⟨1,zero_lt_one,by simp [h]⟩
  obtain ⟨p,hp,hm⟩ := hD.exists_isMinOn h
    (show ContinuousOn (fun p : StripPoint => p.2.1.2.1^2) D by fun_prop)
  refine ⟨p.2.1.2.1^2/2,half_pos (sq_pos_of_pos (hg p hp)),?_⟩
  intro z hz
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact hm hz

theorem field (hD : IsCompact D) (hg : ∀ p ∈ D, 0 < p.2.1.2.1)
    (hV : 0 ≤ V) (hs : s.LocalChoice D (velocities Body.kinetic V)) :
    ∃ w : StripPoint → Body, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      (∀ j : ℕ, ∃ B : ℝ, ∀ p, ‖iteratedFDeriv ℝ j w p‖ ≤ B) ∧
      (∀ p, ‖Body.kinetic (w p)‖ ≤ V) ∧
      (∀ p ∈ D, ∃ v ∈ s.good p, w (toPaper p) = physicalSpeed p.2.1.2.1 v) ∧
      (∀ i, ∀ p ∈ toPaper '' D, fromPaper p ∈ s.use i → NearLip (s.read i) (fromPaper p) →
        Filter.limsup (fun u : ℝ => dist (s.read i (fromPaper (p + u • direction (w p))))
          (s.read i (fromPaper p)) / |u|) (𝓝[≠] 0) ≤ s.rate i) ∧
      ∀ i, 0 ≤ s.rate i → ∀ {a b : ℝ} (γ : ℝ → StripPoint),
        (∀ t ∈ Icc a b, HasDerivAt γ (direction (w (γ t))) t) →
        (∀ t ∈ Icc a b, NearLip (s.read i) (fromPaper (γ t))) →
        (∀ t ∈ Icc a b, γ t ∈ toPaper '' (D ∩ s.use i)) →
        eVariationOn (s.read i ∘ (fromPaper ∘ γ)) (Icc a b) ≤
          ENNReal.ofReal (s.rate i * (b-a)) := by
  obtain ⟨δ,hd,hq⟩ := floor_positive hD hg
  obtain ⟨v,hv,hu,hw⟩ := s.choose_field hD (velocities_convex _ _)
    (show ‖Body.kinetic 0‖ ≤ V by simpa using hV) hs
  have hc := StripField.paper_smooth hv hd
  have ht := StripField.paper_support hv hd
  have he (p) (hp : p ∈ D) :
      v.paper δ (toPaper p) = physicalSpeed p.2.1.2.1 (v.joint p) := by
    rw [StripField.paper_eq hd (show 2*δ ≤ (toPaper p).2.1.2.1 from hq p hp),
      fromPaper_toPaper (hg p hp)]
    exact congrArg (fun u => physicalSpeed u (v.joint p)) (Real.sqrt_sq (hg p hp).le)
  refine ⟨v.paper δ,hc,ht,?_,StripField.paper_bound hu,
    fun p hp => ⟨v.joint p,hw _ hp,he p hp⟩,?_,?_⟩
  · intro j
    exact (ht.iteratedFDeriv j).exists_bound_of_continuous
      (hc.continuous_iteratedFDeriv (m := j) (WithTop.coe_le_coe.mpr le_top))
  · rintro i _ ⟨p,hp,rfl⟩
    rw [fromPaper_toPaper (hg p hp),he p hp]
    intro hi hl
    have hu := physical_pointtest (hg p hp) hl ((hw p hp).2 i hi)
    have hline (u : ℝ) : fromPaper (toPaper p +
        u • direction (physicalSpeed p.2.1.2.1 (v.joint p))) =
        physicalRay p (physicalSpeed p.2.1.2.1 (v.joint p)) u := by
      simp [physicalRay,fromPaper,toPaper,direction]
    simp_rw [hline]
    exact hu
  intro i hi a b γ hγ hl hγ'
  apply s.physical_variation hw hd i hi γ hγ hl
  intro t ht
  obtain ⟨p,hp,hp'⟩ := hγ' t ht
  rw [← hp',fromPaper_toPaper (hg _ hp.1)]
  exact ⟨hq p hp.1,hp⟩

end Critical.Trajectory.Sensors
