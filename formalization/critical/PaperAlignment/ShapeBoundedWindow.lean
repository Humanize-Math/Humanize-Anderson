import PaperAlignment.ShapeScalePairs
import PaperAlignment.VaryEndpointMeterResult

/-! Any nonzero limit law determines the full asymptotics of the
endpoint clock, even without convergence of the clock as an input. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology VaryEndpoint Modes
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u m : ℝ} {x : ℕ → Frame} {c : ℕ → ℝ}


structure BoundedWindow (x : ℕ → Frame) : Prop where
  cutoff : Tendsto (fun n => (x n).i.ε) atTop (𝓝 0)
  size : ∃ C : ℝ, ∀ᶠ n in atTop, matrixCube (x n).G (C / (x n).i.length)
  bound : ∃ D : ℝ, ∀ᶠ n in atTop, |error 0 (x n).i (x n).G| ≤ D

theorem BoundedWindow.converges (hx : BoundedWindow x) {ν : Law} {θ : ℝ}
    (ht : Tendsto (fun n => (x n).law ψ W (c n)) atTop (𝓝 ν))
    (hν : 0 < score ν) (ha : Waves.Accurate ν θ) :
    Window atTop (θ-correction ψ) (fun n => (x n).i) (fun n => (x n).G) := by
  refine ⟨hx.cutoff,.of_forall fun n => (x n).symm,hx.size,?_⟩
  let f (n : ℕ) := error 0 (x n).i (x n).G
  have he (v : ℝ) (n : ℕ) : error v (x n).i (x n).G = f n - v := by
    unfold f error
    ring
  obtain ⟨C,hC⟩ := hx.size
  obtain ⟨D,hD⟩ := hx.bound
  apply tendsto_of_subseq_tendsto
  intro σ hσ
  have hf : ∀ᶠ n in atTop, (f ∘ σ) n ∈ Set.Icc (-D) D :=
    (hσ.eventually hD).mono fun _ h => abs_le.mp h
  obtain ⟨v,_,τ,hτ,hv⟩ := isCompact_Icc.tendsto_subseq' hf.frequently
  have hs := hσ.comp hτ.tendsto_atTop
  have hw : Window atTop v (fun n => (x (σ (τ n))).i) (fun n => (x (σ (τ n))).G) := by
    refine ⟨hx.cutoff.comp hs,.of_forall fun n => (x (σ (τ n))).symm,
      ⟨C,hs.eventually hC⟩,?_⟩
    simp only [he]
    simpa only [sub_self,Function.comp_def] using hv.sub_const v
  have hm := positive_cluster (x := x ∘ σ ∘ τ) (c := c ∘ σ ∘ τ) hw (ht.comp hs) hν
  have hu := Waves.coupling_unique ha hm.2.1 rfl
  rw [show θ - correction ψ = v by linarith only [hu]]
  exact ⟨τ,hw.reciprocal⟩

theorem BoundedWindow.corrected (hx : BoundedWindow x) {i : ℕ → Cutoff}
    (hi : Tendsto i atTop (Cutoff.approach u))
    (hd : Tendsto (fun n => Paper.BL.ld (physicalLaw φ W (i n) (atMass φ W (i n) m))
      ((x n).law ψ W (c n))) atTop (𝓝 0)) :
    Window atTop (u+correction φ-correction ψ) (fun n => (x n).i) (fun n => (x n).G) := by
  have hν := (family φ W u).windowLimit
  have ht : Tendsto (fun n => (i n,atMass φ W (i n) m)) atTop (window φ W u (𝓝 m)) := by
    refine (window_spec φ W).mpr ⟨hi,?_⟩
    simp only [offset]
    exact tendsto_const_nhds
  exact hx.converges (c := c) (close_laws ((hν.weak m).comp ht) hd)
    (positive (hν.nonGaussian m)) (raw_concentration φ W u m)

end Critical.Shape
