import PaperAlignment.GapKernel
import Critical.AlarmMaskKernelRate
import Critical.AlarmFluxTwo

/-! T:gap, the ordinary and marked kernels, for any fixed gap
and commutator budget. Both bounds are on the complex kernel,
before taking a real part. -/
noncomputable section
namespace Critical.Shield.Endpoint
open MeasureTheory Filter Set FixedMass PAM4D
open scoped NNReal Topology FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500

open Alarm Alarm.OffBall.Source.Mark Alarm.Mass Decay Modes Seed

variable {a : RealAxis.HeatSymbol} {d : Kinetic} {t w δ B κ C γ : ℝ} {ht : 0 < t}

theorem product_bound (b : Sources a d w ht C γ) (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < δ)
    (hk : 0 < κ) (p : Medium a d (w^2) δ) (hp : p.Localize κ) (x y : UnitTorus) :
    ‖physicalHeatSmoothedKernel ht (product p) (x,y)‖ ≤
      farCost δ C κ/w^4*Real.exp (-(min κ γ/128)*(dist x y/w)) := by
  have hc := b.size
  have htip : 0 ≤ tip δ C κ := by unfold tip; positivity
  have he : physicalHeatSmoothedKernel ht (product p) (x,y) =
      ⟪vector ht p x,vector ht p y⟫_ℂ := by
    change ⟪physicalHeatVector ht x,product p (physicalHeatVector ht y)⟫_ℂ = _
    rw [product_pair]
    change ⟪p.state (physicalHeatDomain ht x),p.state (physicalHeatDomain ht y)⟫_ℂ = _
    rw [p.solve,p.solve]
    rfl
  rw [he,div_eq_mul_inv,←inv_pow]
  rcases dist_nonneg (x := x) (y := y) |>.eq_or_lt with h|h
  · rw [← h,zero_div,mul_zero,Real.exp_zero,mul_one]
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul (vector_norm b hw hd p x)
      (vector_norm b hw hd p y) (norm_nonneg _) (by positivity)).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (by positivity))
    exact le_of_eq (by ring)
  let T := dist x y/w/128
  have hT : 0 ≤ T := by unfold T; positivity
  have sep : 48*(T*w) + 48*(T*w) < dist x y := by
    rw [show T*w = dist x y/128 by unfold T; field_simp; ring]
    linarith only [h]
  have h₁ := vector_close b hw hu hd hk p hp hT x
  have h₂ := vector_close b hw hu hd hk p hp hT y
  have hb := (h₁.inner h₂ sep).trans (add_le_add
    (mul_le_mul_of_nonneg_left (vector_norm b hw hd p y) (by positivity))
    (mul_le_mul_of_nonneg_right (vector_norm b hw hd p x) (by positivity)))
  refine hb.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg (C/δ)))
      (by positivity)) (Real.exp_pos _).le))
  rw [show -(min κ γ/128)*(dist x y/w) = -(min κ γ*T) by unfold T; ring]
  exact le_of_eq (by ring)

def Admissible (δ B : ℝ) (marked : Bool) (w : ℝ) (V : UnitTorusOperator) : Prop :=
  2*Real.pi*w ≤ 1 ∧ ∃ (G : KineticMatrix) (hG : matrixCube G (1/8))
    (p : Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ),
    Prepared p.U w B ∧ V = (if marked then product p else p.effective)

private theorem time_bound {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1/4) (hw : 0 < w) (hu : w ≤ 1) :
    4*(σ*w^2) ≤ 1 := by
  have hv := mul_le_of_le_one_right hσ.le (pow_le_one₀ hw.le hu (n := 2))
  linarith only [hv,hσ']

theorem effective_family (hd : 0 < δ) (hb : 0 ≤ B) :
    Family (Admissible δ B false) 6 := by
  intro σ hσ hu
  obtain ⟨C,b,hC,hb',h⟩ := kernel_exponential hσ hd hb
  refine ⟨C,b,hC,hb',?_⟩
  rintro w hw hw' V ⟨hπ,G,hG,p,hp,rfl⟩ z
  exact h hw hw' hπ (mul_pos hσ (sq_pos_of_pos hw)) rfl (time_bound hσ hu hw hw')
    hG p hp z.1 z.2

theorem marked_family (hd : 0 < δ) (hb : 0 ≤ B) :
    Family (Admissible δ B true) 4 := by
  intro σ hσ hu
  have htail : DiagonalTail σ σ := diagonal_tail hσ σ
  obtain ⟨C,γ,hC,hγ,hbase⟩ := htail.sources hσ
  obtain ⟨κ,hκ,hlocal⟩ := matrix_localize hd hb
  refine ⟨farCost δ C κ,min κ γ/128,by unfold farCost tip; positivity,by positivity,?_⟩
  rintro w hw hw' V ⟨hπ,G,hG,p,hp,rfl⟩ z
  have hh := hbase hw hw' hπ (mul_pos hσ (sq_pos_of_pos hw)) le_rfl le_rfl
    (time_bound hσ hu hw hw') hG
  exact product_bound hh hw hw' hd hκ p (hlocal hw hw' hπ hG p hp) z.1 z.2

theorem kernel_derivatives (hd : 0 < δ) (hb : 0 ≤ B) :
    Estimates (Admissible δ B false) 6 ∧ Estimates (Admissible δ B true) 4 :=
  ⟨Family.derivatives (effective_family hd hb),Family.derivatives (marked_family hd hb)⟩

#print axioms kernel_derivatives

end Critical.Shield.Endpoint