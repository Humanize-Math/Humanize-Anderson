import Critical.JointCount

/-! A polynomial observation window separates scales at which
the same-scale counting estimate is sufficient from those at which
one counts the total number of active levels. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter
open scoped FixedMass ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 95000

variable {β N τ E D n U S L K : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ) (F : ℕ → C(UnitTorus,ℝ))

theorem covering_sparse (hn : 0 < n) (hd : 1 ≤ D) (hk : 0 ≤ K) (hu : 0 < U)
    (ht : Real.exp (-2*β*N) ≤ (1/2:ℝ)^2) {k : ℕ} (h : k < r.k)
    (hw : ∀ l < k, (r.tiles l).localCount (markedCell r F l) D K)
    (he : 256*K*(m.C*n+4)^4/D^4 ≤ E^2/(32*U)) :
    m.sparseVolume r F n (D^2) E U k := by
  intro l hl hlt y
  let w := Real.sqrt (r.t (l+1))
  let t := r.t (k+1)
  let R := (m.C*n+1)*Real.sqrt t
  have hc := m.size
  have hp : 0 < t := r.pos _
  have hr : 0 < R := by unfold R; positivity
  have hw' : 0 < w := Real.sqrt_pos.mpr (r.pos _)
  have hd' := zero_lt_one.trans_le hd
  have hei : D*w ≤ Real.sqrt t := by
    refine Real.le_sqrt_of_sq_le ?_
    unfold w
    rw [mul_pow,Real.sq_sqrt (r.pos _).le]
    exact hlt.le
  have hei' : D*w ≤ 1/2 := hei.trans
    (Real.sqrt_le_iff.mpr ⟨by norm_num, (r.last _ h).trans ht⟩)
  have ha := (r.tiles l).occupied (markedCell r F l) hw' hd' hei' hk hr y (hw l hl)
  have hsub : {z | F l z ≠ 0} ∩ patch n m.C t y ⊆
      {z | dist z y ≤ R ∧ markedCell r F l ((r.tiles l).label z)} :=
    fun z hz => ⟨Metric.mem_closedBall.mp hz.2,z,rfl,hz.1⟩
  have he' : D*w+(R+2*w) ≤ (m.C*n+4)*Real.sqrt t := by
    unfold R
    linarith only [hei,(le_mul_of_one_le_left hw'.le hd).trans hei]
  have hh : t ≤ t/(10*s.δ) := le_div_self hp.le (by have := s.pos; positivity)
    (by linarith only [s.small])
  refine (measureReal_mono hsub).trans (ha.trans ?_)
  calc
    _ ≤ 256*K*((m.C*n+4)*Real.sqrt t)^4/D^4 := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by change 0 ≤ D*w+(R+2*w); positivity) he' 4) (by positivity))
        (by positivity)
    _ = (256*K*(m.C*n+4)^4/D^4)*t^2 := by
      rw [mul_pow,show Real.sqrt t ^ 4 = t^2 by
        rw [show 4=2*2 from rfl,pow_mul,Real.sq_sqrt hp.le]]
      ring
    _ ≤ _ := mul_le_mul he (pow_le_pow_left₀ hp.le hh 2) (sq_nonneg _) (by positivity)

def packingPower (J p : ℕ) := Ladder.power (2*J)+p+2

theorem packing_cost (J p : ℕ) (hk : 0 ≤ K) (hl : 1 ≤ L) (hn : 0 < n)
    (hn' : n ≤ L) (hs : 0 < S) (hs' : S ≤ L)
    (ht : 128*(256*K*(m.C+4)^4) ≤ L) :
    256*K*(m.C*n+4)^4/(L^packingPower J p)^4 ≤
      (Ladder.leakage S (2*J))^2/(32*L^p) := by
  let a := Ladder.power (2*J)
  have hp := zero_lt_one.trans_le hl
  have hC := m.size
  have h₁ : m.C*n+4 ≤ (m.C+4)*L := by
    linarith only [mul_le_mul_of_nonneg_left hn' hC.le,hl]
  have h₂ : 128*(256*K*(m.C*n+4)^4) ≤ L*L^4 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h₁ 4)
      (by positivity : 0 ≤ 256*K)) (by norm_num : (0:ℝ) ≤ 128)).trans ?_
    rw [mul_pow]
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right ht (pow_nonneg hp.le 4))
  have h₃ : (L*L^4)*(L^a)^2*L^p ≤ (L^packingPower J p)^4 := by
    rw [← pow_mul,← pow_mul,← pow_succ',← pow_add,← pow_add]
    apply pow_le_pow_right₀ hl
    unfold packingPower
    change 4+1+a*2+p ≤ (a+p+2)*4
    omega
  have h₄ := (mul_le_mul_of_nonneg_right (mul_le_mul h₂
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hs.le hs' a) 2)
    (sq_nonneg _) (by positivity)) (pow_nonneg hp.le p)).trans h₃
  change _ ≤ (2*S^a)⁻¹^2/(32*L^p)
  rw [inv_pow,← one_div,div_div,div_le_div_iff₀ (by positivity) (by positivity)]

  linarith only [h₄]

end Critical.Shield.Method

