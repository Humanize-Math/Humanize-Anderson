import Critical.LayerRun

/-! Quadratic-form and spectral lower bounds before a full insertion.
The preceding gap survives the drift to the next layer time. Any
partial mask adds a positive form, and the isotropic correction at
half that time dominates the anisotropic correction. -/
noncomputable section
namespace Critical.Modes.Run
open PAM4D FixedMass Readout MeasureTheory
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 450000

theorem isotropic (H : RealAxis.HeatSymbol) {a : ℝ} (ha : 0 < a) (u : UnitTorusL2) :
    (⟪Screen.corr H (2*a) u,u⟫_ℂ).re ≤
      (⟪u,freeCorrection 1 a zero_lt_one ha u⟫_ℂ).re := by
  rw [← Screen.corr_iso ha,← inner_conj_symm u (Screen.corr Screen.iso a u),Complex.conj_re]
  have ht : 0 < 2*a := by positivity
  refine hasSum_le (fun k => ?_) (Screen.corr_sum H ht u) (Screen.corr_sum Screen.iso ha u)
  have hc := Screen.corr_rescale ht (massiveFrequency_pos zero_lt_one k)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    (show (1:ℝ)/2*massiveFrequency 1 k ≤ H.ω k by linarith only [H.lower k])
  rw [show 2*a*(1/2) = a by ring] at hc
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem partial_increase {n : ℕ} (l : CutLayer Ω n) (ω : Ω)
    (x : Cells.Mask n) (f : UnitTorusDomain) :
    Screen.form (l.start.A ω) f ≤ (⟪(f:UnitTorusL2),(l.sample x).A ω f⟫_ℂ).re := by
  have he : (l.sample x).A ω f = l.start.A ω f + l.U x ω (f:UnitTorusL2) := by
    rw [Sample.apply,Sample.apply]
    exact (add_assoc _ _ _).symm
  rw [Screen.form,← inner_conj_symm (l.start.A ω f) (f:UnitTorusL2),Complex.conj_re,
    he,inner_add_right,Complex.add_re]
  exact le_add_of_nonneg_right ((l.mask x ω).correction_nonneg l.amplitude l.time l.Φ _)

variable {cells : ℕ → ℕ} {L : ∀ i, CutLayer Ω (cells i)}
  {ω : Ω} {k : ℕ} {D δ B : ℝ} (h : Run L ω k D δ B)

include h

theorem partial_gap (j : ℕ) (hj : j < k) (x : Cells.Mask (cells j))
    (a : ℝ) (ha : 0 < a) (he : 2*a = (L j).t) (f : UnitTorusDomain) :
    (5*δ)/a * ‖(f:UnitTorusL2)‖^2 ≤
      (⟪(f:UnitTorusL2),((L j).sample x).A ω f⟫_ℂ).re +
      (⟪(f:UnitTorusL2),freeCorrection 1 a zero_lt_one ha (f:UnitTorusL2)⟫_ℂ).re := by
  have ht : h.t j ≤ 2*a := by rw [he]; exact (h.times j hj).1
  have hu : 2*a ≤ (1+10*δ/2)*h.t j := by rw [he]; exact (h.times j hj).2
  have hg := h.evolution.at_radius hj.le ht hu f
  rw [show 5*δ/a = 10*δ/(2*a) by ring]
  exact hg.trans (add_le_add (partial_increase (L j) ω x f) (isotropic h.a ha _))

theorem partial_eigen (j : ℕ) (hj : j < k) (x : Cells.Mask (cells j))
    (a : ℝ) (ha : 0 < a) (he : 2*a = (L j).t) (i : ℕ) :
    let d := (L j).sample x
    5*δ ≤ (d.energy ω i +
      (⟪d.basis ω i,freeCorrection 1 a zero_lt_one ha (d.basis ω i)⟫_ℂ).re)*a := by
  let d := (L j).sample x
  exact (div_le_iff₀ ha).mp (GapCount.gap_of_form (δ := 5*δ)
    (v := d.basis ω) (e := d.energy ω) (A := d.A ω) (L := freeCorrection 1 a zero_lt_one ha)
    (d.mem ω) (d.eig ω) (h.partial_gap j hj x a ha he) i)

end Critical.Modes.Run

