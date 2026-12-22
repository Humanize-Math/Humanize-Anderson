import Critical.PhysicalStay

/-!
# Small-coupling rates for the first contact estimate, T:stay

The corrector error, squared residual and high-energy contribution
give powers 1/2, 1/8 and 2 of the coupling. The scalar comparison
has power 1/4. The physical estimate is uniform over the positive
microscopic radii up to g².
-/
noncomputable section
namespace Critical.Trajectory.FirstContact
open FixedMass PAM4D Filter Topology
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

private def total (A B C L F g : ℝ) :=
  A*g^(1/4:ℝ) + ((2*B*g^(1/2:ℝ) + 2*C*g^(1/8:ℝ)) + (L*g^2)*F)

private theorem eventually_small (A B C L F : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, total A B C L F g < δ := by
  have hc : Continuous (total A B C L F) := by
    unfold total
    exact (continuous_const.mul (Real.continuous_rpow_const (by norm_num))).add
      (((continuous_const.mul (Real.continuous_rpow_const (by norm_num))).add
        (continuous_const.mul (Real.continuous_rpow_const (by norm_num)))).add
        ((continuous_const.mul (continuous_id.pow 2)).mul continuous_const))
  have hz : total A B C L F 0 = 0 := by
    rw [total,Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0),
      Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0),Real.zero_rpow (by norm_num : (1/8:ℝ) ≠ 0)]
    simp
  exact ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
    (gt_mem_nhds (hz.trans_lt hδ))

private theorem residual_power {g : ℝ} (hg : 0 < g) :
    g^(43/8:ℝ) / g^4 = g^(11/8:ℝ) := by
  rw [← Real.rpow_natCast g 4,← Real.rpow_sub hg]
  norm_num

private theorem combine {A B C L q E D S G g F : ℝ} (hg : 0 < g) (hf : 0 ≤ F)
    (hq : q ≤ A*g^(1/4:ℝ)) (he : E ≤ B*g^(7/4:ℝ))
    (hd : D/G^2 ≤ C*g^(11/8:ℝ)) (hs : S/G ≤ L*g^2) :
    q + ((2*E + 2*D/G^2)/g^(5/4:ℝ) + S/G*F) ≤ total A B C L F g := by
  unfold total
  refine add_le_add hq (add_le_add ?_ (mul_le_mul_of_nonneg_right hs hf))
  rw [mul_div_assoc (2:ℝ) D]
  refine (div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2)))
    (Real.rpow_nonneg hg.le (5/4:ℝ))).trans_eq ?_
  rw [add_div,← mul_assoc,← mul_assoc (2:ℝ) C,mul_div_assoc,mul_div_assoc (2*C),
    ← Real.rpow_sub hg,← Real.rpow_sub hg]
  norm_num

/-- Dimensionless operators with η = g^(5/4), G = g² and S = s². -/
theorem stay_rate (f : UnitTorusL2) (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ S E D : ℝ,
      S ≤ g^4 → E ≤ K*g^(7/4:ℝ) → D ≤ K*g^(43/8:ℝ) →
      K*g^(1/4:ℝ) + ((2*E + 2*D/(g^2)^2)/g^(5/4:ℝ) + S/g^2*‖f‖^2) < δ := by
  filter_upwards [self_mem_nhdsWithin,eventually_small K K K 1 (‖f‖^2) hδ] with g hg ht
  change 0 < g at hg
  intro S E D hs he hd
  refine lt_of_le_of_lt (combine hg (sq_nonneg ‖f‖) le_rfl he ?_ ?_) ht
  · refine (div_le_div_of_nonneg_right hd (sq_nonneg _)).trans_eq ?_
    rw [← pow_mul,mul_div_assoc,residual_power hg]
  · refine (div_le_div_of_nonneg_right hs (sq_nonneg _)).trans_eq ?_
    field_simp
    ring

/-- For the original operator, the factor ε⁻⁴ in the squared residual
cancels the two factors ε⁻² in the gap. This is the scalar comparison
in both InitialResidual and RecordResidual. -/
theorem physical_stay_rate (f : UnitTorusL2) (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ ε E D : ℝ,
      0 < ε → ε ≤ g^2 → E ≤ K*g^(7/4:ℝ) → D ≤ K*g^(43/8:ℝ)/ε^4 →
      g^(5/4:ℝ)/g*boundaryGaussianFirstAbs +
        ((2*E + 2*D/(g^2/(2*ε^2))^2)/g^(5/4:ℝ) + 1/(g^2/(2*ε^2))*‖f‖^2) < δ := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_small boundaryGaussianFirstAbs K (4*K) 2 (‖f‖^2) hδ] with g hg ht
  change 0 < g at hg
  intro ε E D hε hs he hd
  refine lt_of_le_of_lt (combine hg (sq_nonneg ‖f‖) ?_ he ?_ ?_) ht
  · have hh : g^(5/4:ℝ)/g = g^(1/4:ℝ) := by
      calc
        _ = g^(5/4:ℝ)/g^(1:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_sub hg]; norm_num
    rw [hh,mul_comm]
  · refine (div_le_div_of_nonneg_right hd (sq_nonneg _)).trans_eq ?_
    rw [← residual_power hg]
    field_simp
    ring
  · rw [one_div,inv_div,div_le_iff₀ (sq_pos_of_pos hg),mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hs 2) (by norm_num)

end Critical.Trajectory.FirstContact

