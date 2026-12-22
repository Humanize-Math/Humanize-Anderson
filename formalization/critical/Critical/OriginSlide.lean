import Critical.OriginRemove

/-! The canonical cutoff on a logarithmic parameter line.
Only its spatial scale enters the cubic test. -/
noncomputable section
namespace Critical.Tangent.Origin
open Filter Topology
set_option maxHeartbeats 370000

variable {N A L θ g t C H J ℓ M d w a : ℝ}

open PAM4D FixedMass Modes TwoLoop TwoLoop.Return
variable {φ : UnitTorusMollifier} {Q G : KineticMatrix} {ε c : ℝ}


open Trajectory.FirstContact.Outer MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {i j : Cutoff} {h : ℝ}
local notation "μ" => (P : Measure Ω)

def slide (ε h : ℝ) : Cutoff :=
  if hp : ε*Real.exp (-h) ∈ Set.Ioo (0:ℝ) 1 then
    ⟨ε*Real.exp (-h),1,hp.1,hp.2,zero_lt_one⟩
  else ⟨1/2,1,by norm_num,by norm_num,zero_lt_one⟩

theorem slide_eps (hi : i.ε = ε*Real.exp (-h)) : (slide ε h).ε = i.ε := by
  have hh : ε*Real.exp (-h) ∈ Set.Ioo (0:ℝ) 1 := hi ▸
    (show i.ε ∈ Set.Ioo (0:ℝ) 1 from ⟨i.positive,i.small⟩)
  rw [slide,dif_pos hh,hi]

theorem wave_eq (hQ : matrixCube Q (1/8)) (he : i.ε = j.ε) :
    wave W φ hQ ε ℓ c g a w h i = wave W φ hQ ε ℓ c g a w h j := by
  cases i
  cases j
  dsimp only at he
  subst_vars
  rfl

def field (φ : UnitTorusMollifier) (hQ : matrixCube Q (1/8)) (ε ℓ c g a w h : ℝ) :=
  wave W φ hQ ε ℓ c g a w h (slide ε h)

def driftSample (φ : UnitTorusMollifier) (hQ : matrixCube Q (1/8)) (ε ℓ c g a w h : ℝ) :=
  firstMoment W φ hQ ε ℓ c g a w h (slide ε h)

def varianceSample (φ : UnitTorusMollifier) (hQ : matrixCube Q (1/8)) (ε ℓ c g a w h : ℝ) :=
  secondMoment W φ hQ ε ℓ c g a w h (slide ε h)

theorem sample_limits (h₁ : 2 < ε⁻¹) (h₂ : 4*φ.radius < ε⁻¹)
    (ht : 0 < (ε*ℓ)^2) (hu : (ε*ℓ)^2 ≤ 1) (hQ : matrixCube Q (1/8))
    (hg : 0 < g) (c a w : ℝ) :
    ∀ᶠ h : ℝ in 𝓝 0, driftSample W φ hQ ε ℓ c g a w h = meanCurve φ Q ε ℓ c g a w h ∧
      ∃ i : Cutoff, i.ε = ε * Real.exp (-h) ∧ Tendsto (tail W φ Q ε ℓ c g a w h i) atTop
        (𝓝 (varianceSample W φ hQ ε ℓ c g a w h - varianceCurve φ Q ε ℓ c g a w h)) := by
  filter_upwards [changes W h₁ h₂ ht hu hQ hg c a w] with h hh
  obtain ⟨i,hi,hm,hv⟩ := hh
  have he := wave_eq (φ := φ) (ε := ε) (ℓ := ℓ) (c := c) (g := g)
    (a := a) (w := w) (h := h) W hQ (slide_eps hi)
  constructor
  · rw [driftSample,firstMoment,he]
    exact tendsto_nhds_unique (limit_first W hQ ht) hm
  refine ⟨i,hi,?_⟩
  rw [varianceSample,secondMoment,he]
  exact (limit_second W hQ ht).sub hv

end Critical.Tangent.Origin
