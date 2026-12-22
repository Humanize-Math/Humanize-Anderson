import PaperAlignment.SingleWavePolar

/-! Lift the quadratic estimate to a single mixed entry. -/
noncomputable section
namespace Critical.Readout.WaveControl
open Filter MeasureTheory Finset FixedMass PAM4D Absolute Modes Collar.Node
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance singleWaveEntriesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {μ : ProbabilityMeasure Ω}
  {c : ℝ} {s : Schedule c} {r : Rates s.budget} {i : ℕ}
  {K : Ω → Fourier} {A : Ω → Hamiltonian}
local notation "C" => unitTorusL2Conjugation


variable (x : WaveControl r i μ K A)

def plane (s : Schedule c) (i : ℕ) (b : Sample Ω) (j k : ℕ) (ω : Ω) :=
  nodes (s.data i) (s.scalar i) b.A (j+1) (k+1) ω

def delta (j k : ℕ) (ω : Ω) := plane s i x.left j k ω - plane s i x.right j k ω

theorem delta_symm (j k : ℕ) (hj : j ∈ range s.n) (hk : k ∈ range s.n)
    (ω : Ω) : Transpose (x.delta j k ω) :=
  (grid_transpose x.left ω (x.real₁ ω) s i (j+1) (k+1)
    ((x.ends.left_aux j hj).regular (k+1) (mem_range.mp hk) ω).some.resolved_spec.1).sub
    (grid_transpose x.right ω (x.real₂ ω) s i (j+1) (k+1)
      ((x.ends.right_aux j hj).regular (k+1) (mem_range.mp hk) ω).some.resolved_spec.1)

private theorem normalize {u : UnitTorusL2} (hu : C u = u) (hp : u ≠ 0) :
    ∃ f : RealVector, ∀ T, entry u T = ‖u‖^2 * entry f.vec T := by
  let z := (‖u‖⁻¹:ℝ)
  let v : UnitTorusL2 := (z:ℂ) • u
  have hn := norm_pos_iff.mpr hp
  have hv : ‖v‖ = 1 := by
    rw [show v = (z:ℂ) • u from rfl,norm_smul,Complex.norm_real,Real.norm_of_nonneg
      (show 0 ≤ z from (inv_pos.mpr hn).le),inv_mul_cancel₀ hn.ne']
  have hc : C v = v := by
    unfold v
    rw [unitTorusL2Conjugation_smul,Complex.conj_ofReal,hu]
  refine ⟨⟨v,hv,hc⟩,fun T => ?_⟩
  change _ = _ * entry ((z:ℂ) • u) T
  rw [entry,entry,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  unfold z
  field_simp
  ring

theorem quadratic {u : UnitTorusL2} (hu : C u = u) (hn : ‖u‖ ≤ 1)
    (j : ℕ) (hj : j ∈ range s.n) (k : ℕ) (hk : k ∈ range s.n) :
    Integrable (fun ω => |entry u (x.delta j k ω)|) (μ : Measure Ω) ∧
    (∫ ω, |entry u (x.delta j k ω)| ∂(μ : Measure Ω)) ≤ r.liftCost i := by
  have hc : 0 ≤ r.liftCost i := by
    unfold Rates.liftCost
    have := r.nonneg
    positivity
  by_cases hp : u = 0
  · subst u
    simpa [entry] using hc
  obtain ⟨f,hf⟩ := normalize hu hp
  have he (ω : Ω) : |entry u (x.delta j k ω)| = ‖u‖^2 *
      |waveObs f s i x.left.A (j+1) (k+1) ω - waveObs f s i x.right.A (j+1) (k+1) ω| := by
    rw [hf,abs_mul,abs_of_nonneg (sq_nonneg _),delta,←entry_diff]
    rfl
  simp_rw [he]
  refine ⟨?_,?_⟩
  · have hi (b : Sample Ω) (H : ControlLine (s.data i) (s.scalar i) (r.aux i) b.A (j+1)) :
        Integrable (waveObs f s i b.A (j+1) (k+1)) (μ : Measure Ω) :=
      (integrable_const (r.aux i)).mono' (measured_wave f s i j k b).aestronglyMeasurable
        (.of_forall fun ω => (Real.norm_eq_abs _).trans_le ((entry_le f.unit _).trans
          (H.line.bound _ (mem_range.mp hk) ω)))
    exact ((hi x.left (x.ends.left_aux j hj)).sub
      (hi x.right (x.ends.right_aux j hj))).abs.const_mul _
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (x.positive f j hj k hk) (sq_nonneg ‖u‖)).trans ?_
  exact mul_le_of_le_one_left hc (pow_le_one₀ (norm_nonneg _) hn)

theorem bilinear {u v : UnitTorusL2} (p : Pair u v)
    (j : ℕ) (hj : j ∈ range s.n) (k : ℕ) (hk : k ∈ range s.n) :
    (∫ ω, |read u v (x.delta j k ω)| ∂(μ : Measure Ω)) ≤ 2*r.liftCost i := by
  obtain ⟨a,b,ha,ha',hb,hb',h⟩ := p.polar
  obtain ⟨ia,ea⟩ := x.quadratic ha ha' j hj k hk
  obtain ⟨ib,eb⟩ := x.quadratic hb hb' j hj k hk
  have hm' (b : Sample Ω) : Measurable (fun ω => read u v (plane s i b j k ω)) :=
    Complex.continuous_re.measurable.comp
      ((innerSL ℂ u).measurable.comp
        ((measured b s i j (k+1) (Nat.succ_pos k)).apply_continuousLinearMap v))
  have hm : Measurable (fun ω => |read u v (x.delta j k ω)|) := by
    simp_rw [delta,←read_sub]
    exact ((hm' x.left).sub (hm' x.right)).abs
  have hi := (ia.add ib).mono' hm.aestronglyMeasurable (.of_forall
    fun ω => by rw [Real.norm_eq_abs,abs_abs]; exact h _ (x.delta_symm _ _ hj hk ω))
  refine (integral_mono hi (ia.add ib) (fun ω => h _ (x.delta_symm _ _ hj hk ω))).trans ?_
  rw [integral_add' ia ib,two_mul]
  exact add_le_add ea eb

end Critical.Readout.WaveControl
