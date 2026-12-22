import Critical.CollarPrepared

/-! A polynomial budget at the site; the only negative power of
the radius is the one present in the physical resolvent estimate. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open LocalAverage
variable {n g h δ D : ℝ} {a : ℕ}

private theorem budget_le (hn : 1 ≤ n) (hd : 0 ≤ D) (_hh : 0 < h)
    (hg : 0 < g) (hs : g⁻¹ ≤ n) (hw : h⁻¹ ≤ n^a) :
    LocalAverage.budget D h n g (n^24) ≤
      (4*(2*(2*D+1))+2*(4*(4*Real.pi*Real.exp 5)))*n^(a+50) := by
  have hn' := zero_lt_one.trans_le hn
  unfold LocalAverage.budget
  rw [div_eq_mul_inv,add_mul]
  refine add_le_add (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hn)) ?_
  refine le_trans (b := n^a*(2*((n^24)^2*(4*(4*Real.pi*Real.exp 5*n*n))))) ?_ ?_
  · gcongr
  · rw [pow_add]
    exact le_of_eq (by ring)

private theorem affine {x y F : ℝ} (hf : 0 ≤ F) (hy : 1 ≤ y) (hx : x ≤ D*y)
    (hc : 0 ≤ C) : F*cost C x x ≤ F*cost C D D*y := by
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hf
  rw [cost_form,cost_form,add_mul,mul_assoc ((C+3)^2),add_mul D D]
  exact add_le_add (le_mul_of_one_le_right (by positivity) hy)
    (mul_le_mul_of_nonneg_left (add_le_add hx hx) (sq_nonneg _))

def constant (D δ : ℝ) :=
  let C := loss D+3
  let K := Real.sqrt (1+2*loss D)
  let Q := 4*(2*(2*δ⁻¹+1))+2*(4*(4*Real.pi*Real.exp 5))
  (2*K*Real.sqrt (1+C)+2)^2 * cost C Q Q * (1+(2/(5*δ))^2)

theorem allowance_le (hn : 1 ≤ n) (hd : 0 < δ) (hD : 0 ≤ D) (hh : 0 < h)
    (hg : 0 < g) (hs : g⁻¹ ≤ n) (hw : h⁻¹ ≤ n^a) :
    allowanceAt D h n g δ ≤ constant D δ*n^(a+50) := by
  unfold allowanceAt price constant
  dsimp only
  rw [mul_right_comm _ (1+(2/(5*δ))^2) (n^(a+50))]
  exact mul_le_mul_of_nonneg_right
    (affine (sq_nonneg _) (one_le_pow₀ hn) (budget_le hn (inv_nonneg.mpr hd.le) hh hg hs hw)
      (by unfold loss; positivity)) (by positivity)

theorem pay_le {w ε : ℝ} (hn : 1 ≤ n) (hd : 0 < δ) (hD : 0 ≤ D) (hh : 0 < h)
    (hg : 0 < g) (hs : g⁻¹ ≤ n) (hw : h⁻¹ ≤ n^a) (hp : 0 < w) (he : ε ≤ w^2) :
    2*n^24*(allowanceAt D h n g δ/w^2)+2*ε/(w^2)^2 ≤
      (2*constant D δ+2)*n^(a+74)*(2*w^2)⁻¹*2 := by
  have h₀ := zero_lt_one.trans_le hn
  have hl := allowance_le hn hd hD hh hg hs hw
  refine (add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hl (sq_nonneg w))
    (by positivity : 0 ≤ 2*n^24))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
        (sq_nonneg _))).trans ?_
  have hh' : 2/(w^2) ≤ 2/(w^2)*n^(a+74) := le_mul_of_one_le_right
    (by positivity) (one_le_pow₀ hn)
  rw [show 2*w^2/(w^2)^2 = 2/(w^2) by field_simp; ring]
  refine (add_le_add le_rfl hh').trans_eq ?_
  rw [pow_add,pow_add]
  field_simp
  ring

end Critical.Collar
