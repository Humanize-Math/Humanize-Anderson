import PaperAlignment.VaryEndpointMeterResult

/-! Compactness is forced along a subsequence by any failure of escape.
The masses need not belong to intervals selected by the shooting construction. -/
noncomputable section
namespace Critical.VaryEndpoint
open PAM4D FixedMass MeasureTheory Filter Topology Trajectory.Chart Shooting
open Shield.Method.Vary.MatrixStart
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {x : ℕ → Frame} {u : ℝ} {ν : Law} {c : ℕ → ℝ}

theorem meter_section
    (hs : ¬Tendsto (fun n => score ((x n).law φ W (c n))) atTop (𝓝 0)) :
    ∃ (w : PAM4D.Grid 4 → ℂ) (ε : ℝ), FourierForm.Bounded w ∧ FourierForm.flip w = w ∧
      0 < ε ∧ ∃ᶠ n in atTop, ε ≤ probeTest ((x n).law φ W (c n)) MatrixProbe.diag w := by
  by_contra hno
  apply hs
  apply quadratic_escape (fun n => (x n).law φ W (c n)) (MatrixProbe.law : Measure _)
    MatrixProbe.q MatrixProbe.measurable (by norm_num : (1:ℝ) ≤ 9)
    (fun _ => .of_forall MatrixProbe.moments)
  refine .of_forall fun z => ?_
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε/4 := by positivity
  have hh (j : Fin 4) : ∀ᶠ n in atTop, ¬ε/4 ≤
      probeTest ((x n).law φ W (c n)) MatrixProbe.diag (MatrixProbe.tests z j) :=
    not_frequently.mp (fun h => hno ⟨_,_,MatrixProbe.tests_bounded z j,
      MatrixProbe.tests_real z j,he,h⟩)
  filter_upwards [eventually_all.mpr hh] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ probeTest _ _ _ from
    integral_nonneg fun _ => quadraticDetector_nonneg _)]
  by_contra! hle
  obtain ⟨j,hj⟩ := MatrixProbe.select z ((x n).real_symmetric φ W (c n)) hle
  exact hn j hj

theorem meter_compact [StandardBorelSpace Ω] [Nonempty Ω]
    (hw : Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    {w : PAM4D.Grid 4 → ℂ} {ε : ℝ} (hw₁ : FourierForm.Bounded w)
    (hw₂ : FourierForm.flip w = w) (hε : 0 < ε)
    (htest : ∀ᶠ n in atTop, ε ≤ probeTest ((x n).law φ W (c n)) MatrixProbe.diag w) :
    ∃ (σ : ℕ → ℕ) (ν : Law), StrictMono σ ∧
      Tendsto (fun n => (x (σ n)).law φ W (c (σ n))) atTop (𝓝 ν) ∧ NonGaussian testLaw ν := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨j,p,hp⟩ := (Single.tested φ W).exists
  obtain ⟨a,r,D,k,hc,ht⟩ := (hp.matrix_inputs hT hw).diagonal_meter hw hw₁ hw₂ hε htest
    p.rate p.upper p.tiny le_rfl hT (j:=j) rfl rfl rfl (by decide : (16002:ℕ) ≤ 25001)
  let I := fun n => (c n,c n)
  have hc' : IsCompact (closure (⋃ n, (x n).law φ W '' points (I n))) := by
    refine compact_dyadic hw I k (D:=D) p.rate ?_
    filter_upwards [ht] with n hn z hz l hl hl'
    have hzc : z = c n := le_antisymm hz.2 hz.1
    subst z
    obtain ⟨v,_,_,hv⟩ := hn l hl hl'
    exact ⟨_,Set.mem_range_self v,hv⟩
  have hm (n : ℕ) : (x n).law φ W (c n) ∈ closure (⋃ n, (x n).law φ W '' points (I n)) :=
    subset_closure (Set.mem_iUnion.mpr ⟨n,c n,⟨le_rfl,le_rfl⟩,rfl⟩)
  obtain ⟨ν,_,σ,hσ,hν⟩ := hc'.tendsto_subseq hm
  refine ⟨σ,ν,hσ,hν,?_⟩
  apply hc.cluster (x:=x ∘ σ) (c:=c ∘ σ) (D:=D) (k:=k) p.rate
    ((Shield.Method.Vary.MatrixStart.last hw).comp hσ.tendsto_atTop) _ hν
  filter_upwards [hσ.tendsto_atTop.eventually ht] with n hn
  exact hn.verified

variable {Ξ : Type*} [MeasurableSpace Ξ] {Q : ProbabilityMeasure Ξ}
  {V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ξ)}

theorem cluster_of_not_escape
    (hw : Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (hs : ¬Tendsto (fun n => score ((x n).law φ V (c n))) atTop (𝓝 0)) :
    ∃ (τ : ℕ → ℕ) (ν : Law), StrictMono τ ∧
      Tendsto (fun n => (x (τ n)).law φ V (c (τ n))) atTop (𝓝 ν) ∧
      NonGaussian testLaw ν ∧ Waves.Accurate ν (u+Shape.correction φ) ∧
      ∀ᵐ f ∂(ν : Measure Fourier), Waves.thetaReading f = u+Shape.correction φ := by
  obtain ⟨Q',⟨V'⟩⟩ := countable_white_noise V
  simp_rw [Frame.law_eq_of_whiteNoiseLaw φ V V'] at hs ⊢
  obtain ⟨w,ε,h₁,h₂,hε,hfreq⟩ := meter_section hs
  obtain ⟨σ,hσ,hσ'⟩ := extraction_of_frequently_atTop hfreq
  have sub {ρ : ℕ → ℕ} (h : StrictMono ρ) :
      Window atTop u (fun n => (x (ρ n)).i) (fun n => (x (ρ n)).G) :=
    ⟨hw.cutoff.comp h.tendsto_atTop,h.tendsto_atTop.eventually hw.symmetric,
      ⟨_,h.tendsto_atTop.eventually hw.size.choose_spec⟩,hw.reciprocal.comp h.tendsto_atTop⟩
  obtain ⟨τ,ν,hτ,hν,hng⟩ := meter_compact (x:=x ∘ σ) (c:=c ∘ σ) (φ:=φ) (W:=V')
    (sub hσ) h₁ h₂ hε (.of_forall hσ')
  refine ⟨σ ∘ τ,ν,hσ.comp hτ,hν,?_⟩
  exact positive_cluster (x:=x ∘ (σ ∘ τ)) (c:=c ∘ (σ ∘ τ))
    (sub (hσ.comp hτ)) hν (score_positive ν hng)

end Critical.VaryEndpoint
