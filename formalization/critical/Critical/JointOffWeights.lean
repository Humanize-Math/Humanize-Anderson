import Critical.JointOffAssemble
import FixedMass.PhysicalNonlinearMeshRates

/-! The equal periodic mesh has side comparable to the source radius.
Use the physical polynomial weight of the centre rather than a
hypothetical list of weights. The reading radius is logarithmic in
the relative radius. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 670000

variable {β N L B ρ R K A : ℝ} {n : ℕ}

def cellWeight (R : ℝ) (u : Cubes n) := coarsePolynomialWeight R (unitCoarseGridCentre n u)

theorem weight_pos (R : ℝ) (u : Cubes n) : 0 < cellWeight R u := by
  unfold cellWeight coarsePolynomialWeight
  positivity

theorem weight_small (R : ℝ) (u : Cubes n) : |cellWeight R u| ≤ 1 := by
  rw [abs_of_pos (weight_pos R u)]
  exact coarsePolynomialWeight_le_one _

theorem weight_mass : ∃ D : ℝ, 0 ≤ D ∧
    ∀ {ρ R : ℝ} {n : ℕ}, 0 < n → 0 < ρ → 0 < R → ρ ≤ R →
      ρ/2 ≤ 1/(n:ℝ) → 1/(n:ℝ) ≤ ρ →
      (ρ/R)^4*(∑ u : Cubes n, |cellWeight R u|) ≤ D := by
  obtain ⟨D,hD,h⟩ := exists_coarseMeshWeight_scaled_sums_le
  refine ⟨D,hD,?_⟩
  intro ρ R n hn hρ hr hle h₁ h₂
  letI : Fact (0 < 1/R) := ⟨by positivity⟩
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by positivity))
    (h hn hr hρ hle h₁ h₂).1
  intro u _
  rw [abs_of_pos (weight_pos R u)]
  exact le_mul_of_one_le_left (weight_pos R u).le (by norm_num : (1:ℝ) ≤ 3^6)

theorem weight_inside (hn : 0 < n) (hr : 0 < R) (h₂ : 1/(n:ℝ) ≤ ρ) (hle : ρ ≤ R)
    {ψ : Test} (hψ : ∀ x y, ‖ψ (x,y)‖ ≤ (A/R^2)*coarsePolynomialWeight R x)
    (ha : 0 ≤ A) (u : Cubes n) :
    ∀ x ∈ unitCoarseGridSource n u, ∀ y, ‖ψ (x,y)‖ ≤ (A*3^6/R^2)*cellWeight R u := by
  intro x hx y
  refine (hψ x y).trans ((mul_le_mul_of_nonneg_left
    (coarsePolynomialWeight_le_coarseMeshWeight hn hr (h₂.trans hle) u hx)
    (by positivity : 0 ≤ A/R^2)).trans_eq ?_)
  unfold cellWeight coarseMeshWeight
  ring

theorem grid_number (hρ : 0 < ρ) (hu : ρ ≤ 1) :
    ∃ n : ℕ, 0 < n ∧ ρ/2 ≤ 1/(n:ℝ) ∧ 1/(n:ℝ) ≤ ρ := by
  let n := ⌈1/ρ⌉₊
  have hn : 1/ρ ≤ (n:ℝ) := Nat.le_ceil _
  have hn' := (by positivity : 0 < 1/ρ).trans_le hn
  have h : (n:ℝ) ≤ 1/ρ + 1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/ρ)).le
  refine ⟨n,by exact_mod_cast hn',?_,?_⟩
  · rw [le_div_iff₀ hn']
    have hh := mul_le_mul_of_nonneg_right h hρ.le
    rw [add_mul,div_mul_cancel₀ _ hρ.ne'] at hh
    linarith only [hh,hu]
  · rw [div_le_iff₀ hn',mul_comm]
    exact (div_le_iff₀ hρ).mp hn

theorem grid_volume (hn : 0 < n) (h₂ : 1/(n:ℝ) ≤ ρ) (u : Cubes n) :
    unitCoarseGridSource n u ⊆ Metric.closedBall (unitCoarseGridCentre n u) (ρ/2) ∧
    (volume : Measure UnitTorus).real (unitCoarseGridSource n u) ≤ ρ^4 := by
  refine ⟨(unitCoarseGridSource_subset_ball hn u).trans
    (Metric.closedBall_subset_closedBall (div_le_div_of_nonneg_right h₂ (by norm_num))),?_⟩
  rw [Measure.real_def,volume_unitCoarseGridSource hn u,ENNReal.toReal_ofReal (by positivity)]
  exact pow_le_pow_left₀ (by positivity) h₂ _

def reading (K q ρ : ℝ) := K*(1+|Real.log q|)*ρ

theorem palette (hn : 0 < n) (hρ : 0 < ρ) (h₁ : ρ/2 ≤ 1/(n:ℝ))
    (hk : 0 < K) {q H D : ℝ} (hh : 0 ≤ H) (hd : 0 ≤ D) (hpad : D ≤ H*ρ) :
    ∃ b : ℕ, 2*(2*reading K q ρ + D) ≤ (b:ℝ)/(n:ℝ) ∧
      (((2*b+1)^4:ℕ):ℝ) ≤ (8*(2*K+H)+3)^4*(1+|Real.log q|)^4 := by
  have h : 2*reading K q ρ + D ≤ (2*K*(1+|Real.log q|)+H)*ρ := by
    unfold reading
    linarith only [hpad]
  exact ⟨_, nonlinear_logPalette_ceil_bounds hn hρ
    (by unfold reading; positivity : 0 ≤ 2*reading K q ρ + D)
    (by positivity : 0 ≤ 2*K) hh (le_add_of_nonneg_right (abs_nonneg _)) h₁ h⟩

theorem margin_bound {φ : UnitTorusMollifier} {s : Seed.Setup β} (m : Method s)
    (i : Cutoff) (r : Seed.Mesh s N (micro L B i)) (hl : 0 ≤ L) (hb : 0 < B)
    {j : ℕ} (hj : j < r.k) (hρ : 0 < ρ) (ht : r.t j ≤ ρ^2) :
    m.padding φ i r j ≤ 2*m.separation φ L B * ρ := by
  have hw : Real.sqrt (r.t (j+1)) ≤ 2*ρ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    refine (r.drift _ hj).2.trans ?_
    have h := mul_le_mul_of_nonneg_right s.small (r.pos j).le
    linarith only [h,ht,r.pos j]
  have h := m.separation_bound φ i r hl hb (le_refl 1) j hj
  have hc := m.cellRadius_pos r zero_lt_one j
  have hu := mul_le_mul_of_nonneg_left hw (m.separation_pos φ L B).le
  linarith only [hc,h,hu,mul_pos (m.separation_pos φ L B) hρ]

end Critical.Shield.Alarm.OffBall

