import PaperAlignment.VaryOriginCommon

/-! Compact extraction with a shared origin on the two arrays. -/
noncomputable section
open Filter Topology
namespace Critical.Scheme
variable {I K X : Type*} [TopologicalSpace K] [MetricSpace X]
variable (S : Scheme I K X) (D : Coordinates K)
variable [CompactSpace K] [FirstCountableTopology K] [CompleteSpace X]

theorem two_origins {u : ℝ} (h : S.Approximation)
    {i : ℕ → I} (hi : Tendsto i atTop S.cutoff)
    {Z Z' : ℕ → ℕ → K} {ν ν' : X} {e e' : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (he' : Tendsto e' atTop (𝓝 0))
    (hs : ∀ᶠ j in atTop, ∀ᶠ n in atTop, dist ν (S.coarse j (Z n j)) ≤ e j)
    (hs' : ∀ᶠ j in atTop, ∀ᶠ n in atTop, dist ν' (S.coarse j (Z' n j)) ≤ e' j)
    (ht : ∀ a : ℝ, S.CrossBounds D u (fun n => S.data (i n) a) Z)
    (ht' : ∀ a : ℝ, S.CrossBounds D u (fun n => S.data (i n) a) Z')
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    ∃ (ρ : ℕ → ℕ) (s t : ℝ) (v : ℕ → ℝ), StrictMono ρ ∧
      Tendsto (fun n => S.displaced (i (σ (ρ n))) s) atTop (𝓝 ν) ∧
      Tendsto (fun n => S.displaced (i (σ (ρ n))) t) atTop (𝓝 ν') ∧
      (∀ j, Tendsto (fun n => S.delta (Z (σ (ρ n))) (Z' (σ (ρ n))) j) atTop (𝓝 (v j))) ∧
      Tendsto v atTop (𝓝 (t-s)) := by
  obtain ⟨p,τ,hτ,hp⟩ := CompactSpace.tendsto_subseq (fun n => S.data (i (σ n)) 0)
  obtain ⟨z,γ,hγ,hz⟩ := CompactSpace.tendsto_subseq (fun n => Z (σ (τ n)))
  obtain ⟨z',ξ,hξ,hz'⟩ := CompactSpace.tendsto_subseq (fun n => Z' (σ (τ (γ n))))
  let ρ := τ ∘ γ ∘ ξ
  have hρ : StrictMono ρ := hτ.comp (hγ.comp hξ)
  have hk := hσ.comp hρ.tendsto_atTop
  have h₀ : Tendsto (fun n => S.data (i (σ (ρ n))) 0) atTop (𝓝 p) :=
    hp.comp (hγ.comp hξ).tendsto_atTop
  have h₁ : Tendsto (Z ∘ σ ∘ ρ) atTop (𝓝 z) := hz.comp hξ.tendsto_atTop
  have h₂ : Tendsto (Z' ∘ σ ∘ ρ) atTop (𝓝 z') := hz'
  have hu := S.cross_shadow h h₁ he (hs.mono fun _ hj => hk.eventually hj)
  have hu' := S.cross_shadow h h₂ he' (hs'.mono fun _ hj => hk.eventually hj)
  obtain ⟨s,hv,hl⟩ := S.common_origin D h (hi.comp hk) h₀ h₁ hu (fun a => (ht a).reindex hk)
  obtain ⟨t,hv',hl'⟩ := S.common_origin D h (hi.comp hk) h₀ h₂ hu' (fun a => (ht' a).reindex hk)
  refine ⟨ρ,s,t,S.delta z z',hρ,hl,hl',?_,S.delta_sub hv hv'⟩
  intro j
  exact ((h.mass_cont j).continuousAt.tendsto.comp (tendsto_pi_nhds.mp h₂ j)).sub
    ((h.mass_cont j).continuousAt.tendsto.comp (tendsto_pi_nhds.mp h₁ j))

end Critical.Scheme
