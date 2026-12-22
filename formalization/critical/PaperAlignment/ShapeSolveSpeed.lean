import PaperAlignment.ShapeSolveCorrection

/-! Physical cutoff speeds after the two changes of coordinates. -/
noncomputable section
namespace Critical.Tangent.Match.ShapeSolve
open Filter Set Topology
set_option maxHeartbeats 850000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


variable {r : Readings E} {N a b n L K σ : ℝ} {H : E} {p : Budget} {x : Data E}

/-- A physical direction is in mass, coupling and kinetic coordinates.
The rows themselves differentiate in scaled mass and squared coupling. -/
def vector (σ g : ℝ) (u : Data E) : Velocity E := (1,σ^2*u.1,2*g*u.2.1,u.2.2)

def physical (p : Budget) (σ a b : ℝ) (H : E) (x : Data E) : Data E :=
  ((a+x.1)/σ^2,(b+p.g*x.2.1)/(2*p.g),H+x.2.2)

theorem vector_physical (p : Budget) {σ : ℝ} (hσ : 0 < σ) (a b : ℝ) (H : E) (x : Data E) :
    vector σ p.g (physical p σ a b H x) = test p a b H (1,x) := by
  have hg := p.coupling
  rw [test_coordinates]
  simp only [vector,physical,mul_div_cancel₀ _ (sq_pos_of_pos hσ).ne',
    mul_div_cancel₀ _ (by positivity : 2*p.g ≠ 0)]

def price (C K : ℝ) := (K+cost C+184*(1+C))*64^2

theorem price_pos {C K : ℝ} (hc : 0 ≤ C) (hk : 0 ≤ K) : 0 < price C K := by
  unfold price cost
  positivity

theorem scalar_price {a x : ℝ} (hL : 200 ≤ L) (hs : Real.exp (-2*L) ≤ σ)
    (ha : |a| ≤ Real.exp L) (hx : |x| ≤ 1) :
    Real.exp (-6*L) * |(a+x)/σ^2| ≤ 1/100 := by
  have hσ := (Real.exp_pos _).trans_le hs
  have he : 200 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  rw [abs_div,abs_of_pos (sq_pos_of_pos hσ),← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hσ)]
  calc
    _ ≤ Real.exp (-6*L)*(2*Real.exp L) :=
      mul_le_mul_of_nonneg_left ((abs_add_le a x).trans (by linarith)) (Real.exp_pos _).le
    _ = 2*Real.exp (-5*L) := by
      rw [mul_left_comm,←Real.exp_add]
      ring_nf
    _ ≤ 1/100*Real.exp L*Real.exp (-5*L) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = 1/100*(Real.exp (-2*L))^2 := by
      rw [mul_assoc, ←Real.exp_add,sq,←Real.exp_add]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hs 2) (by norm_num)

theorem Corrected.prices (h : Corrected r p n a b H x)
    (hn : 1 ≤ n) (hL : 200 ≤ L) (hg : p.g^2*L ≤ 64)
    (hb : |b| ≤ K*(p.g^2)^2) (hH : ‖H‖ ≤ K*p.g^2) (hK : 0 ≤ K) :
    |x.1| ≤ 1 ∧ L^2*|b+p.g*x.2.1| ≤ price p.C K ∧ L*‖H+x.2.2‖ ≤ price p.C K := by
  have hp := p.coupling
  have hc := p.constant
  have hz : 0 ≤ cost p.C := by unfold cost; positivity
  have hL' : 0 ≤ L := by linarith
  have hw := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num : (-1/200:ℝ) ≤ 0)
  have he := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num : (-1/50:ℝ) ≤ 0)
  refine ⟨h.scalar.trans ((mul_le_of_le_one_right hp.le he).trans ?_),?_,?_⟩
  · exact (le_mul_of_one_le_left hp.le p.large).trans p.unit
  · calc
      _ ≤ L^2*(K*(p.g^2)^2 + cost p.C*(p.g^2)^2) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hb
          (h.variance.trans (mul_le_of_le_one_right (by positivity) hw)))) (sq_nonneg _)
      _ = (K+cost p.C)*(p.g^2*L)^2 := by ring
      _ ≤ (K+cost p.C)*64^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hg 2) (by positivity)
      _ ≤ price p.C K := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) (by norm_num)
  calc
    _ ≤ L*(K*p.g^2+184*(1+p.C)*p.g^2) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hH
        (h.kinetic.trans (mul_le_of_le_one_right (by positivity) hw)))) hL'
    _ = (K+184*(1+p.C))*(p.g^2*L) := by ring
    _ ≤ price p.C K := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

end Critical.Tangent.Match.ShapeSolve
