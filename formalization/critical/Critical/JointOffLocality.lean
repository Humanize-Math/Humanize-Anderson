import Critical.JointOffSource
import FixedMass.PhysicalKernelSourceCellLocality

/-! A logarithmic completion radius suffices for a normalized
kernel cell. The locality input is only a comparison near the
centre of the reading region, together with off-diagonal decay. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 740000

variable {γ H ρ R K A : ℝ} {j : ℕ}

theorem log_cost (hγ : 0 < γ) (hh : 0 ≤ H) :
    ∃ K : ℝ, 32*Real.pi ≤ K ∧ ∀ {q ρ : ℝ}, 0 < q → q ≤ 1 → 0 < ρ →
      ρ ≤ reading K q ρ/(32*Real.pi) ∧
      H*Real.exp (-(γ*(reading K q ρ/ρ))) ≤ q^5/2 := by
  let K := 32*Real.pi+(5+2*H)/γ
  have hk : 32*Real.pi ≤ K := le_add_of_nonneg_right (by positivity)
  have hk' : 0 < K := by unfold K; positivity
  have he : 5 + 2*H ≤ γ*K := by
    unfold K
    rw [mul_add,mul_div_cancel₀ _ hγ.ne']
    exact le_add_of_nonneg_left (by positivity)
  have hb : 2*H ≤ Real.exp (γ*K) := by linarith only [he,Real.add_one_le_exp (γ*K)]
  refine ⟨K,hk,?_⟩
  intro q ρ hq hq' hρ
  unfold reading
  constructor
  · rw [le_div_iff₀ (by positivity : 0 < 32*Real.pi),mul_comm ρ]
    exact mul_le_mul_of_nonneg_right (hk.trans
      (le_mul_of_one_le_right hk'.le (le_add_of_nonneg_right (abs_nonneg _)))) hρ.le
  rw [mul_div_cancel_right₀ _ hρ.ne']
  have hu : 5 ≤ γ*K := (le_add_of_nonneg_right (by positivity : 0 ≤ 2*H)).trans he
  have hx : Real.exp (-γ*K*|Real.log q|) ≤ q^5 := by
    have hl := Real.log_nonpos hq.le hq'
    rw [abs_of_nonpos hl,← Real.exp_log hq,Real.log_exp,← Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    linarith only [mul_le_mul_of_nonpos_right hu hl]
  rw [show -(γ*(K*(1+|Real.log q|))) = -(γ*K)+(-γ*K*|Real.log q|) by ring,
    Real.exp_add,Real.exp_neg,← mul_assoc,← div_eq_mul_inv]
  have hs : H/Real.exp (γ*K) ≤ 1/2 :=
    (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith only [hb])
  exact (mul_le_mul hs hx (Real.exp_pos _).le (by norm_num)).trans_eq (by ring)

structure Local (F : Tape j → Test) (ρ H γ : ℝ) : Prop where
  decay : ∀ a x y, |F a (x,y)| ≤ H*ρ⁻¹^6*Real.exp (-(γ*(dist x y/ρ)))
  near : ∀ (R : ℝ), ρ ≤ R/(32*Real.pi) → ∀ (z : UnitTorus) (a b : Tape j),
    (∀ i, ∀ t ∈ testing R z, (a i t).re = (b i t).re) →
    ∀ x y, dist x z ≤ R/(32*Real.pi) → dist y z ≤ R/(32*Real.pi) →
      |F a (x,y) - F b (x,y)| ≤ H*ρ⁻¹^6*Real.exp (-(γ*(R/ρ)))

theorem local_normalized (hγ : 0 < γ) (hh : 0 ≤ H) (ha : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ρ R : ℝ} {n j : ℕ}, 0 < n → 0 < ρ → 0 < R → ρ ≤ R →
      1/(n:ℝ) ≤ ρ → ∀ {F : Tape j → Test}, Local F ρ H γ →
      ∀ ψ : Test, (∀ x y, ‖ψ (x,y)‖ ≤ (A/R^2)*coarsePolynomialWeight R x) →
      ∀ u : Cubes n, ∀ a b : Tape j,
        (∀ l, ∀ z ∈ testing (reading K (ρ/R) ρ) (unitCoarseGridCentre n u),
          (a l z).re = (b l z).re) →
        |cell ρ R F ψ u a - cell ρ R F ψ u b| ≤ (ρ/R)^5/2 := by
  obtain ⟨B,hB,h⟩ := exists_abs_physicalKernelSourceCellPairing_sub_le_of_near_exp hγ
  obtain ⟨K,hK,hl⟩ := log_cost (by positivity : 0 < γ/(128*Real.pi))
    (by positivity : 0 ≤ A*3^6*B*H)
  refine ⟨K,(by positivity : 0 < 32*Real.pi).trans_le hK,?_⟩
  intro ρ R n j hn hρ hr hle h₂ F hf ψ hψ u a b hab
  letI : Fact (0 < 1/ρ) := ⟨by positivity⟩
  have hq : 0 < ρ/R := div_pos hρ hr
  have hw := weight_pos R u
  obtain ⟨h₁,h₃⟩ := hl hq ((div_le_one hr).mpr hle) hρ
  have hs := grid_volume hn h₂ u
  have hd := h hρ h₁ (unitCoarseGridCentre n u) (unitCoarseGridSource n u)
    (measurableSet_unitCoarseGridSource n u) hs.1 hs.2 (F a) (F b) hh
    (hf.decay a) (hf.decay b) (hf.near _ h₁ _ a b hab) ψ
    (by positivity : 0 ≤ (A*3^6/R^2)*cellWeight R u)
    (weight_inside hn hr h₂ hle hψ ha u)
  have hp := mul_pos (sq_pos_of_pos hq) hw
  unfold cell
  rw [← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact hd.trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h₃ hp.le))

end Critical.Shield.Alarm.OffBall.Source

