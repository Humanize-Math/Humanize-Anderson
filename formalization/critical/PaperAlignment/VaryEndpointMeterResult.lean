import PaperAlignment.VaryEndpointMeterCluster
import PaperAlignment.VaryEndpointNoise
import PaperAlignment.WaveRecovery

/-! Identification of the corrected parameter of any nontrivial endpoint
cluster law, for arbitrary mass sequences and arbitrary white noise spaces. -/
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
  [StandardBorelSpace Ω] [Nonempty Ω]
  {x : ℕ → Frame} {u : ℝ} {ν : Law} {c : ℕ → ℝ}

theorem meter_rate
    (hw : Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (hν : Tendsto (fun n => (x n).law φ W (c n)) atTop (𝓝 ν)) (hpos : 0 < score ν) :
    NonGaussian testLaw ν ∧ Waves.Accurate ν (u+Shape.correction φ) := by
  have ha : 0 < Single.alpha := by norm_num [Single.alpha]
  have hT := FixedMass.talenti_sharp_sobolev_four
  have hlate : ∀ᶠ j in atTop, NonGaussian testLaw ν ∧
      Single.ThetaRate ν (Waves.theta j) (u+Shape.correction φ) := by
    filter_upwards [Single.tested φ W,Waves.loss_transfer (half_pos ha)] with j hj hloss
    obtain ⟨p,hp⟩ := hj
    have h := hp.matrix_inputs hT hw
    obtain ⟨a,r,hc,ht⟩ := h.cluster_meter hw hν hpos ha p.upper p.tiny le_rfl hT
      (j:=j) rfl rfl rfl (by decide : (16002:ℕ) ≤ 25001)
    refine ⟨hc ν ?_,a.rate hloss (a.calibrated ht)⟩
    filter_upwards [ht] with k hk
    obtain ⟨z,hz,_,_,hd⟩ := hk
    exact ⟨z,hz,hd⟩
  exact ⟨hlate.exists.choose_spec.1,hlate.mono fun _ h => h.2⟩

variable {Ξ : Type*} [MeasurableSpace Ξ] {Q : ProbabilityMeasure Ξ}
  {V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ξ)}

theorem positive_cluster
    (hw : Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (hν : Tendsto (fun n => (x n).law φ V (c n)) atTop (𝓝 ν)) (hpos : 0 < score ν) :
    NonGaussian testLaw ν ∧ Waves.Accurate ν (u+Shape.correction φ) ∧
    ∀ᵐ f ∂(ν : Measure Fourier), Waves.thetaReading f = u+Shape.correction φ := by
  obtain ⟨Q',⟨V'⟩⟩ := countable_white_noise V
  simp_rw [Frame.law_eq_of_whiteNoiseLaw φ V V'] at hν
  obtain ⟨h,hθ⟩ := meter_rate hw hν hpos
  exact ⟨h,hθ,Waves.read_theta hθ⟩

theorem positive_cluster_singular
    {Υ : Type*} [MeasurableSpace Υ] {S : ProbabilityMeasure Υ}
    {ψ : UnitTorusMollifier}
    {U : WhiteNoiseLaw (volume : Measure UnitTorus) (S : Measure Υ)}
    {y : ℕ → Frame} {v : ℝ} {ρ : Law} {d : ℕ → ℝ}
    (hw : Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (hw' : Window atTop v (fun n => (y n).i) (fun n => (y n).G))
    (hν : Tendsto (fun n => (x n).law φ V (c n)) atTop (𝓝 ν)) (hpos : 0 < score ν)
    (hρ : Tendsto (fun n => (y n).law ψ U (d n)) atTop (𝓝 ρ)) (hpos' : 0 < score ρ)
    (hne : u+Shape.correction φ ≠ v+Shape.correction ψ) :
    (ν : Measure Fourier) ⟂ₘ (ρ : Measure Fourier) :=
  Waves.coupling_singular (positive_cluster hw hν hpos).2.1
    (positive_cluster hw' hρ hpos').2.1 hne

end Critical.VaryEndpoint
