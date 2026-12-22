import PaperAlignment.FormDomain

/-! Quadratic form of the massless Euclidean inverse and the sharp
relative bound of its potential, at any fixed relative radius. -/
noncomputable section
namespace Critical.Form
open FixedMass PAM4D MeasureTheory
open scoped InnerProductSpace Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 2400

variable {s κ : ℝ} (hs : 0 < s) (h : H)

def potential (x y : V) := ∫ z, h z * (value x z * value y z)

theorem product_int (x y : V) : Integrable (fun z => h z * (value x z * value y z)) := by
  letI : ENNReal.HolderTriple 4 4 2 := by
    rw [ENNReal.holderTriple_iff, ← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
        ENNReal.toReal_add (by simp) (by simp)]
    norm_num
  have hh : MemLp ((⇑(value x)) * (⇑(value y))) 2 volume := (four y).mul (four x)
  exact (Lp.memLp h).integrable_mul hh

theorem pot_add (x y z : V) :
    potential h (x+y) z = potential h x z + potential h y z := by
  unfold potential
  rw [← integral_add (product_int h x z) (product_int h y z),map_add]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add (value x) (value y)] with t ht
  simp only [ht,Pi.add_apply,add_mul,mul_add]

theorem pot_smul (c : ℝ) (x y : V) :
    potential h (c • x) y = c * potential h x y := by
  unfold potential
  rw [← integral_const_mul,map_smul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c (value x)] with t ht
  simp only [ht,Pi.smul_apply,smul_eq_mul]
  ring

def raw (x y : V) :=
  (∑ i, ⟪grad i x,grad i y⟫_ℝ) + ⟪value x,rareEuclideanCorrection hs (value y)⟫_ℝ -
    potential h x y

theorem symm (x y : V) : raw hs h x y = raw hs h y x := by
  unfold raw
  have eq : potential h x y = potential h y x := by
    unfold potential
    exact integral_congr_ae (.of_forall fun z => by dsimp; rw [mul_comm (value x z)])
  rw [eq,rareEuclideanCorrection_inner_symmetric hs,
    real_inner_comm (value y) (rareEuclideanCorrection hs (value x))]
  congr 2
  exact Finset.sum_congr rfl fun _ _ => real_inner_comm _ _

theorem raw_add (x y z : V) : raw hs h (x+y) z = raw hs h x z + raw hs h y z := by
  simp only [raw,map_add,inner_add_left,Finset.sum_add_distrib,pot_add]
  ring

theorem raw_smul (c : ℝ) (x y : V) : raw hs h (c • x) y = c • raw hs h x y := by
  simp only [raw,map_smul,real_inner_smul_left,← Finset.mul_sum,pot_smul,smul_eq_mul]
  ring

def Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (raw hs h) (raw_add hs h) (raw_smul hs h)
    (fun x y z => by rw [symm hs h x,raw_add,symm hs h y x,symm hs h z x])
    (fun c x y => by rw [symm hs h x,raw_smul,symm hs h y x])

theorem Q_symm (x y : V) : Q hs h x y = Q hs h y x := symm hs h x y

theorem diagonal (x : V) :
    Q hs h x x = gradientEnergy4 (fun i => grad i x) +
      ⟪value x,rareEuclideanCorrection hs (value x)⟫_ℝ -
      ∫ z, h z * (value x z)^2 := by
  change raw hs h x x = _
  rw [grad_sq]
  simp only [raw,potential,sq]

theorem free_diag (x : V) :
    Q hs 0 x x = gradientEnergy4 (fun i => grad i x) +
      ⟪value x,rareEuclideanCorrection hs (value x)⟫_ℝ := by
  rw [diagonal]
  have hz : (∫ z, (0:H) z * (value x z)^2) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure X)] with z hz
    simp [hz]
  rw [hz,sub_zero]

theorem free_pos (x : V) : 0 ≤ Q hs 0 x x := by
  rw [free_diag]
  exact add_nonneg (grad_nonneg _) (rareEuclideanCorrection_form_nonneg hs _)

theorem free_bound (hs' : s ≤ 1) (x : V) : ‖x‖^2 ≤ 2 * Q hs 0 x x := by
  have h₁ := rare_baseline_free_form_lower (value x) (fun i => grad i x) (weak x)
  have h₂ := rareEuclideanCorrection_form_antitone hs hs' (value x)
  rw [norm_sq,free_diag]
  linarith only [h₁,h₂,rareEuclideanCorrection_form_nonneg hs (value x)]

variable {h}
theorem small (hκ : κ ≤ 1) (hh : ‖h‖ ≤ (1-κ)*Real.sqrt sobolevSq) (x : V) :
    κ * Q hs 0 x x ≤ Q hs h x x := by
  have hp := potential_pairing_abs_le (Lp.memLp h) (four x)
  rw [square,Real.sqrt_sq (norm_nonneg _)] at hp
  rw [free_diag,diagonal]
  exact (profile_form_coercivity hκ (Real.sqrt_nonneg _)
    (rareEuclideanCorrection_form_nonneg hs _) hh hp
    (talenti_sharp_sobolev_four (value x) (fun i => grad i x) (Lp.memLp _)
      (fun i => Lp.memLp (grad i x)) (weak x)).2).2

end Critical.Form