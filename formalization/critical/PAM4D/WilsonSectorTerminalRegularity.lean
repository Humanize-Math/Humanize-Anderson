import PAM4D.WilsonSectorCovarianceRegularity

/-! Stationarity extends to the terminal covariance at the closed
mixed-sector Wilson clock. -/

open Function Filter MeasureTheory Polynomial Set
open scoped ContinuousMap Polynomial Topology

noncomputable section

namespace PAM4D

variable {Ω V : Type} [MeasurableSpace Ω] [Fintype V] {P : Measure Ω} [IsProbabilityMeasure P]
  {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Z" => (V × Bool → T)

private theorem wilsonClosedSlice_continuous {Z' : Type} [TopologicalSpace Z']
    (D : ℝ → Z' → ℂ) {t : ℝ} (ht : 0 ≤ t)
    (hD : ContinuousOn (fun p : ℝ × Z' ↦ D p.1 p.2) (Icc 0 t ×ˢ univ)) :
    Continuous (D t) := by
  let e (z : Z') : ℝ × Z' := (t,z)
  have he : Continuous e := continuous_const.prodMk continuous_id
  have hm : MapsTo e univ (Icc 0 t ×ˢ univ) := fun _ _ ↦ ⟨⟨ht,le_rfl⟩,Set.mem_univ _⟩
  exact continuous_iff_continuousOn_univ.mpr (hD.comp he.continuousOn hm)

private theorem wilsonClosedSlice_eq_of_interior {Z' : Type} (D : ℝ → Z' → ℂ)
    {t : ℝ} (ht : 0 < t) (z z' : Z')
    (hD : ∀ p : Z', ContinuousOn (fun v ↦ D v p) (Icc 0 t))
    (hEq : ∀ v ∈ Ico 0 t, D v z = D v z') : D t z = D t z' := by
  haveI : NeBot (𝓝[Ico 0 t] t) := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ico ht.ne]
    exact ⟨ht.le,le_rfl⟩)
  have hAt (p : Z') : Tendsto (fun v ↦ D v p) (𝓝[Ico 0 t] t) (𝓝 (D t p)) :=
    ((hD p) t ⟨ht.le,le_rfl⟩).mono_left (nhdsWithin_mono _ Ico_subset_Icc_self)
  refine tendsto_nhds_unique_of_eventuallyEq (hAt z) (hAt z') ?_
  filter_upwards [self_mem_nhdsWithin (a := t) (s := Ico 0 t)] with v hv
  exact hEq v hv

private theorem wilsonClosedAlongTime_continuousOn {Z' : Type} [TopologicalSpace Z']
    (D : ℝ → Z' → ℂ) {t : ℝ} (p : Z')
    (hD : ContinuousOn (fun q : ℝ × Z' ↦ D q.1 q.2) (Icc 0 t ×ˢ univ)) :
    ContinuousOn (fun v ↦ D v p) (Icc 0 t) := by
  let e (v : ℝ) : ℝ × Z' := (v,p)
  have he : Continuous e := continuous_id.prodMk continuous_const
  have hm : MapsTo e (Icc 0 t) (Icc 0 t ×ˢ univ) := fun _ hv ↦ ⟨hv,Set.mem_univ _⟩
  exact hD.comp he.continuousOn hm

set_option maxHeartbeats 650000 in
theorem wilsonSectorLogEndpointDensity_terminal_continuous
    (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re) (hm : ∀ i, 0 < (m i*u i).re)
    {ε δ ρ γ a : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 < ρ) (hγ : 0 < γ) (ha : 0 < a) (hερ : ε ≤ ρ)
    (G Q : V → ℂ[X]) (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) (A : Ω → C(T,ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1+‖A ω‖)^d) P) :
    Continuous (wilsonSectorLogEndpointDensity (P := P) u m hu huRe hm hε hδ ρ γ a G Q M n A
      (wilsonSectorFullEnd ε ρ γ a)) := by
  let t := wilsonSectorFullEnd ε ρ γ a
  let D := wilsonSectorLogEndpointDensity (P := P) u m hu huRe hm hε hδ ρ γ a G Q M n A
  have h₀ : 0 ≤ t := by
    dsimp only [t]
    rw [wilsonSectorFullEnd_eq ha]
    exact add_nonneg (Real.log_nonneg ((le_div_iff₀ hε).mpr (by simpa using hερ))) (by positivity)
  have hD : ContinuousOn (fun q : ℝ × Z ↦ D q.1 q.2) (Icc 0 t ×ˢ univ) :=
    wilsonSectorLogEndpointDensity_continuousOn u m hu huRe hm hε hδ hρ hγ ha G Q M n hn A hAM hMom
  exact wilsonClosedSlice_continuous D h₀ hD

set_option maxHeartbeats 1100000 in
theorem wilsonSectorLogEndpointDensity_terminal_stationary (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ) {B : ℝ}
    (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ x, |torusRealMollifier L φ x| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (uncurry ξ))
    (hVer : ∀ x, ξ x =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB x))
    (A : Ω → C(T,ℂ)) (hA : ∀ᵐ ω ∂P, ∀ x, A ω x = (ξ x ω : ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1+‖A ω‖)^d) P)
    (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re) (hm : ∀ i, 0 < (m i*u i).re)
    {ε δ ρ γ a : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 < ρ) (hγ : 0 < γ) (ha : 0 < a) (hερ : ε ≤ ρ)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) (root : V) (x : T) (z : Z) :
    let t := wilsonSectorFullEnd ε ρ γ a
    let D := wilsonSectorLogEndpointDensity (P := P) u m hu huRe hm hε hδ ρ γ a G Q M n A
    D t (fun i ↦ x+z i) = D t z := by
  intro t D
  have h₀ : 0 < t := by
    dsimp only [t]
    rw [wilsonSectorFullEnd_eq ha]
    exact add_pos_of_nonneg_of_pos (Real.log_nonneg ((le_div_iff₀ hε).mpr (by simpa using hερ))) (by positivity)
  have hC : ContinuousOn (fun p : ℝ × Z ↦ D p.1 p.2) (Icc 0 t ×ˢ univ) :=
    wilsonSectorLogEndpointDensity_continuousOn u m hu huRe hm hε hδ hρ hγ ha G Q M n hn A hAM hMom
  have hCz (p : Z) : ContinuousOn (fun v ↦ D v p) (Icc 0 t) :=
    wilsonClosedAlongTime_continuousOn D p hC
  refine wilsonClosedSlice_eq_of_interior D h₀ (fun i ↦ x+z i) z hCz ?_
  intro v hv
  let s := wilsonSectorHeatTime ε ρ γ a v
  let r := wilsonSectorRadius ρ γ a s
  have hr : 0 < r := by
    change 0 < wilsonSectorRadius ρ γ a (wilsonSectorHeatTime ε ρ γ a v)
    rw [wilsonSectorRadius_heatTime hε hρ hγ ha hv.2]
    positivity
  have hb : 0 < δ*r^2 := mul_pos hδ (sq_pos_of_pos hr)
  let F (z : Z) := wilsonSectorStochasticEndpointPath (P := P) u m hu huRe G Q M n hb A (s,z)
  have hEq (z : Z) : D v z = F z :=
    wilsonSectorLogEndpointDensity_eq_heat u m hu huRe hm hε hρ hγ ha hδ hv.2 G Q M n A z
  have hStat : F (fun i ↦ x+z i) = F z :=
    wilsonSectorStochasticEndpointPath_stationary hL W hφ hcφ hφM hB ξ hξ hVer A hA
      u m hu huRe hb hG hQ M n root s x z
  exact (hEq _).trans (hStat.trans (hEq z).symm)

end PAM4D
