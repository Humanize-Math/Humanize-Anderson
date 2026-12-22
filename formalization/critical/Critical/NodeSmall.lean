import Critical.NodeGrid

/-! Scale separation at every positive auxiliary node. -/
noncomputable section
namespace Critical.Collar.Node
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 530000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
variable {c : ℝ} (s : Schedule c) (i j k : ℕ)

def Small (s : Schedule c) (i : ℕ) :=
  1 ≤ s.scalar i ∧ s.z i ≤ 1 ∧ ((s.n:ℝ)+1)*s.z i ≤ 1

theorem small : ∀ᶠ i in atTop, Small s i := by
  have he : Tendsto (fun i => s.z i) atTop (𝓝 0) := by
    simpa only [Schedule.z,Function.comp_def,neg_mul] using
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (scale_tendsto.const_mul_atTop s.positive))
  have hh := he.const_mul ((s.n:ℝ)+1)
  rw [mul_zero] at hh
  filter_upwards [he.eventually (ge_mem_nhds zero_lt_one),
    hh.eventually (ge_mem_nhds zero_lt_one)] with i hi hu
  refine ⟨?_,hi,hu⟩
  rw [s.scalar_eq,Real.one_le_exp_iff]
  exact mul_nonneg (by linarith only [s.damping]) (scale_pos i).le

theorem damping_large (hs : Small s i) (hk : 0 < k) : 1 ≤ damping s i k :=
  hs.1.trans (le_mul_of_one_le_left (s.scalar_pos i).le (by exact_mod_cast hk))

theorem damping_small (hs : Small s i) (hk : k ≤ s.n) (ht : t ≤ (s.d i)^2) :
    t*damping s i k ≤ 1 := by
  have h := s.hd i
  have hz := s.hz i
  have hl : (k:ℝ) ≤ (s.n:ℝ)+1 := (Nat.cast_le.mpr hk).trans (le_add_of_nonneg_right zero_le_one)
  unfold damping Schedule.scalar
  refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_
  rw [show (s.d i)^2*((k:ℝ)*((s.z i)^2/(s.d i)^2)) = k*(s.z i)*(s.z i) by field_simp; ring]
  exact (mul_le_of_le_one_right (by positivity) hs.2.1).trans
    ((mul_le_mul_of_nonneg_right hl hz.le).trans hs.2.2)

theorem bounded_addend (hs : Small s i) (hj : j ∈ Finset.range s.n) :
    ‖(((s.d i)^2:ℝ):ℂ) • addend s i (j+1)‖ ≤ 3 := by
  let p := s.data i
  have hn := s.contract i
  have hh : ‖addend s i (j+1)‖ ≤ p.M := by
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hn).trans
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hn).trans
      (p.W_norm j hj))))
  rw [size_addend]
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans ?_
  have hd := s.hd i
  have he : ‖p.D₀‖ ≤ 2/(s.d i)^2 := Dzero_norm hd (s.sep i)
  change (s.d i)^2*(‖p.D₀‖+((s.n:ℝ)+1)*(s.z i/(s.d i)^2)) ≤ 3
  rw [mul_add,mul_left_comm _ ((s.n:ℝ)+1),mul_div_cancel₀ _ (sq_pos_of_pos hd).ne']
  have hc := (le_div_iff₀' (sq_pos_of_pos hd)).mp he
  linarith only [hc,hs.2.2]

end Critical.Collar.Node
