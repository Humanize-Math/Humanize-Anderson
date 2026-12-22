import PaperAlignment.CommonAcrossMeasured

/-! Two independent plans and screening methods at common input noise and parameters. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonAcrossCompleteUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {q' : Plan β} {m' : Method q'.setup}
variable {b : Course (Space Ω) m'} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open MatrixSmoothing
variable {σ A : ℝ} {hσ : 0 < σ} {hu : σ ≤ 1}

/-- Use unrelated finite probe banks and screening heights. Both constructions
see the same physical white noise. The selected methods are independent of
the mass cap, the test width, the rate and the strip number. -/
theorem constructed_across
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hβ : 0 < β) (hu : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ {l l' : ℕ} [NeZero l] [NeZero l']
      (u : Fin l → Pulse) (u' : Fin l' → Pulse) (H H' : ℝ), 103 < H → 103 < H' →
      ∃ (q q' : Plan β) (m : Method q.setup) (m' : Method q'.setup),
        m.H = H ∧ m'.H = H' ∧ m.probes = (orbitBank u).tests ∧
        m'.probes = (orbitBank u').tests ∧
        m.ReadyBasis φ (2+1) B ∧ m'.ReadyBasis φ (2+1) B ∧
        ∀ A J η : ℝ, 0 < A → β ≤ η → η ≤ 1 →
          ∀ {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1),
          ∃ C γ L c R : ℝ, 0 ≤ C ∧ 0 < γ ∧ 0 ≤ L ∧ 0 < c ∧ 0 ≤ R ∧
            ∀ᶠ M in atTop, AcrossMass W φ m m' B A J M ∧
              AcrossScalars W φ m m' B A J η M ∧ AcrossKernels W φ m m' B J A η hσ hσ' M ∧
              AcrossMoments W φ m m' B J A η σ C γ L c R M := by
  filter_upwards [paper_mass_across W φ hu,paper_scalar_across W φ hu,
    paper_common_across W φ hu,paper_moments_across W φ hu] with B he hf hg hi
  intro l l' _ _ u u' H H' h₁ h₂
  obtain ⟨q,m,hd,hδ,_,_,_,_,_,hh,hb,_,hp,⟨d⟩,_⟩ :=
    Method.common_basis φ 2 B u (Density.normalize φ)
      (g := β) (M := 24) (K := 1) (C := 1)
      hβ hu hβ (by linarith) le_rfl zero_lt_one zero_lt_one h₁
  obtain ⟨q',m',hd',hδ',_,_,_,_,_,hh',hb',_,hp',⟨d'⟩,_⟩ :=
    Method.common_basis φ 2 B u' (Density.normalize φ)
      (g := β) (M := 24) (K := 1) (C := 1)
      hβ hu hβ (by linarith) le_rfl zero_lt_one zero_lt_one h₂
  have hc : 103 < m.H := by rw [hh]; exact h₁
  have hc' : 103 < m'.H := by rw [hh']; exact h₂
  refine ⟨q,q',m,m',hh,hh',hp,hp',hb,hb',?_⟩
  intro A J η hA hη hη' σ hσ hσ'
  obtain ⟨C,γ,L,c,R,hC,hγ,hL,hc₀,hR,h⟩ :=
    hi q q' m m' d hc hd hδ d' hc' hd' hδ' A J η hη hη' hσ hσ'
  refine ⟨C,γ,L,c,R,hC,hγ,hL,hc₀,hR,?_⟩
  exact (he q q' m m' d hc hd hδ d' hc' hd' hδ' A J hA).and
    ((hf q q' m m' d hc hd hδ d' hc' hd' hδ' A J η hη hη').and
      ((hg q q' m m' d hc hd hδ d' hc' hd' hδ' A J η hη hη' hσ hσ').and h))

#print axioms constructed_across
end Critical.Shield.Reset
