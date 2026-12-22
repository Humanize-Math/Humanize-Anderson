import Critical.CollarProfile

/-! The radial coordinate has a uniform Lipschitz bound in the
periodic distance, including cubes crossing a period boundary. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open scoped ContinuousMap ContDiff
namespace Profile
variable {F : ℝ → ℝ} {D k r : ℝ} (z : UnitTorus)

def radius (r : ℝ) (x : UnitTorus) := screeningDistanceWeight z r 1 x - 1

theorem near (hr : 0 < r) (hu : r ≤ 1) (x : UnitTorus)
    (hx : 2*Real.pi*dist x z < r) : radius z r x < 1 := by
  have he := (screeningDistanceWeight_bounds z x hr hu zero_le_one).2
  rw [one_div,inv_mul_eq_div] at he
  unfold radius
  exact sub_lt_iff_lt_add.mpr (he.trans_lt ((div_lt_iff₀ hr).mpr (by linarith)))

theorem far_bound (hr : 0 < r) (hu : r ≤ 1) (x : UnitTorus)
    (hx : radius z r x ≤ 8) : dist x z ≤ 14*r := by
  have he := (screeningDistanceWeight_bounds z x hr hu zero_le_one).1
  rw [one_div,inv_mul_eq_div] at he
  unfold radius at hx
  have hh := (div_le_iff₀ hr).mp (he.trans (by linarith : screeningDistanceWeight z r 1 x ≤ 9))
  linarith only [hh,hr]

private theorem derivative (ψ : C(UnitTorus,ℝ))
    (hs : ContDiff ℝ ∞ (fun x => ψ (torusProjection4 1 x))) (i : Fin 4) (x : UnitTorus) :
    let f (s : ℝ) := ψ (torusProjection4 1 (torusRepresentative4 1 x +
      s • (Pi.single i (1:ℝ) : Coordinates 4)))
    HasDerivAt f (deriv f 0) 0 ∧ ‖unitCutoffJet (complexify ψ) i 1 x‖ = ‖deriv f 0‖ := by
  intro f
  let y := torusRepresentative4 1 x
  let e : Coordinates 4 := Pi.single i (1:ℝ)
  have hl : ContDiff ℝ ∞ (fun t : ℝ => y+t • e) := contDiff_const.add (contDiff_id.smul contDiff_const)
  have ha : ContDiff ℝ ∞ f := hs.comp hl
  have hd : HasDerivAt f (deriv f 0) 0 := (ha.differentiable (by simp) _).hasDerivAt
  have hh : ContDiff ℝ ∞ (fun x => complexify ψ (torusProjection4 1 x)) :=
    Complex.ofRealCLM.contDiff.comp hs
  have hu := smoothDirectionalJet_hasDerivAt e y hh 0 0
  simp only [smoothDirectionalJet,zero_smul,add_zero] at hu
  have he : unitCutoffJet (complexify ψ) i 1 x = ((deriv f 0:ℝ):ℂ) := hu.unique hd.ofReal_comp
  exact ⟨hd,by rw [he,Complex.norm_real]⟩

def Good.apply (h : Good F) (hr : 0 < r) (hd : 0 ≤ D)
    (hf : ∀ s, ‖deriv F s‖ ≤ D)
    (hj : ∀ i x, ‖unitCutoffJet (complexify (screeningDistanceWeight z r 1)) i 1 x‖ ≤ k) :
    Shape (D*k) where
  θ := ⟨fun x => F (radius z r x),h.smooth.continuous.comp
    ((screeningDistanceWeight z r 1).continuous.sub continuous_const)⟩
  interval x := h.range _
  smooth := Complex.ofRealCLM.contDiff.comp
    (h.smooth.comp ((screeningDistanceWeight_smooth z hr 1).sub contDiff_const))
  jet i x := by
    let ψ := screeningDistanceWeight z r 1
    let φ : C(UnitTorus,ℝ) := ⟨fun x => F (radius z r x),h.smooth.continuous.comp
      (ψ.continuous.sub continuous_const)⟩
    have hs : ContDiff ℝ ∞ (fun x => φ (torusProjection4 1 x)) :=
      h.smooth.comp ((screeningDistanceWeight_smooth z hr 1).sub contDiff_const)
    obtain ⟨ha,he⟩ := derivative ψ (screeningDistanceWeight_smooth z hr 1) i x
    obtain ⟨hc,hh⟩ := derivative φ hs i x
    have hu := ((h.smooth.differentiable (by simp)) _).hasDerivAt.comp 0 (ha.sub_const 1)
    change ‖unitCutoffJet (complexify φ) i 1 x‖ ≤ D*k
    rw [hh,hc.unique hu,norm_mul,← he]
    exact mul_le_mul (hf _) (hj i x) (norm_nonneg _) hd

end Profile
end Critical.Collar
