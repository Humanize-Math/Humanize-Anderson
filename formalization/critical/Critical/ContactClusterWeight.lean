import Critical.ContactClusterSlots

/-! Dominate a product of seven radial weights by testing the
farthest endpoint relative to the anchor. -/
noncomputable section
namespace Critical.Shield.Method.Cluster
open PAM4D FixedMass MeasureTheory Stay.Source.EndpointKernel
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {b w D : ℝ} {x : UnitTorus} {p : Edge} {r : Two}

def endpoint (t : Four) (i : Fin 4 × Bool) :=
  if i.2 then starts t i.1 else ends t i.1

theorem distribute (hw : 0 < w) (hb : 0 < b)
    (h : ∀ i, dist (endpoint (((0,x),p),r) i) 0 ≤ D) :
    Real.exp (-(b*(D/w))) ≤
      weight7 (radialProfile (b/(7*254)) w) x p r ^ 254 := by
  let d := radialProfile (b/(7*254)) w
  let v := Real.exp (-(b/(7*254)*(D/w)))
  have hv : 0 ≤ v := (Real.exp_pos _).le
  have he (i) : v ≤ d (endpoint (((0,x),p),r) i) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (h i) hw.le) (by positivity)))
  have h₁ : ∀ i : Fin 4, v^2 ≤ d (starts (((0,x),p),r) i)*d (ends (((0,x),p),r) i) := by
    intro i
    rw [sq]
    exact mul_le_mul (he (i,true)) (he (i,false)) hv (hv.trans (he (i,true)))
  have h₂ : v^7 ≤ weight7 d x p r := by
    rw [show v^7 = v*v^2*(v^2*v^2) by ring]
    have h₃ := mul_le_mul (he (0,false)) (h₁ 1) (sq_nonneg _) (hv.trans (he (0,false)))
    have h₄ := mul_le_mul (h₁ 2) (h₁ 3) (sq_nonneg _) ((sq_nonneg _).trans (h₁ 2))
    exact mul_le_mul h₃ h₄ (by positivity) ((by positivity : 0 ≤ v*v^2).trans h₃)
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) h₂ 254)
  unfold v
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem farthest (hw : 0 < w) (hb : 0 < b) (x : UnitTorus) (p : Edge) (r : Two) :
    ∃ i, Real.exp (-(b*(dist (endpoint (((0,x),p),r) i) 0/w))) ≤
      weight7 (radialProfile (b/(7*254)) w) x p r ^ 254 := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => dist (endpoint (((0,x),p),r) i) 0) Finset.univ_nonempty
  exact ⟨i,distribute hw hb (fun k => hi k (Finset.mem_univ _))⟩

end Critical.Shield.Method.Cluster
