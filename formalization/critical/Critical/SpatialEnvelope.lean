import Critical.SpatialPath

/-! Local-to-global transfer with a sharp leading constant.
On doubling the rate one exponential is used to change the center
of the envelope. The other exponential controls distant exceptions. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {m : ℕ} {s τ β M A d H ε C : ℝ}

variable {a b b' R D T : ℝ} {F G : UnitTorus → ℂ} {x y : UnitTorus}

def window (a : ℝ) (x y : UnitTorus) := Real.exp (-a * dist x y)

theorem window_nn (a : ℝ) (x y : UnitTorus) : 0 ≤ window a x y :=
  (Real.exp_pos _).le

theorem window_unit (ha : 0 ≤ a) (x y : UnitTorus) : window a x y ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) dist_nonneg)

theorem window_tri (ha : 0 ≤ a) (x y z : UnitTorus) :
    window a x y * window a y z ≤ window a x z := by
  rw [window,window,window,← Real.exp_add,← mul_add]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (dist_triangle x y z) (neg_nonpos.mpr ha))

theorem window_dbl (a : ℝ) (x y : UnitTorus) :
    window (2*a) x y = window a x y * window a x y := by
  rw [window,window,← Real.exp_add]
  congr 1
  ring

def envelope (a b : ℝ) (F : UnitTorus → ℂ) (x : UnitTorus) :=
  ⨆ y : UnitTorus, window a x y * ‖F y‖ + b

theorem env_le (h : ∀ y, window a x y * ‖F y‖ + b ≤ T) : envelope a b F x ≤ T :=
  ciSup_le h

theorem env_ge (ha : 0 ≤ a) (hf : ∃ K, ∀ x, ‖F x‖ ≤ K) (x y : UnitTorus) :
    window a x y * ‖F y‖ + b ≤ envelope a b F x := by
  obtain ⟨K,hK⟩ := hf
  refine le_ciSup (f := fun z => window a x z * ‖F z‖ + b) ?_ y
  refine ⟨K+b,?_⟩
  rintro _ ⟨z,rfl⟩
  exact add_le_add_right ((mul_le_of_le_one_left (norm_nonneg _) (window_unit ha _ _)).trans (hK _)) _

theorem env_at (ha : 0 ≤ a) (hf : ∃ K, ∀ x, ‖F x‖ ≤ K) (x : UnitTorus) :
    ‖F x‖ + b ≤ envelope a b F x := by
  simpa [window] using env_ge (b := b) ha hf x x

theorem env_nn (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : ∃ K, ∀ x, ‖F x‖ ≤ K) (x : UnitTorus) :
    0 ≤ envelope a b F x :=
  (add_nonneg (norm_nonneg _) hb).trans (env_at ha hf x)

theorem env_move (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : ∃ K, ∀ x, ‖F x‖ ≤ K)
    (x y : UnitTorus) : window a x y * envelope a b F y ≤ envelope a b F x := by
  apply (le_div_iff₀' (show 0 < window a x y from Real.exp_pos _)).mp
  apply env_le
  intro z
  apply (le_div_iff₀' (show 0 < window a x y from Real.exp_pos _)).mpr
  rw [mul_add,← mul_assoc]
  exact (add_le_add (mul_le_mul_of_nonneg_right (window_tri ha _ _ _) (norm_nonneg _))
    (mul_le_of_le_one_left hb (window_unit ha x y))).trans (env_ge ha hf x z)

theorem env_step {p : UnitTorus → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b' ≤ b)
    (hf : ∃ K, ∀ x, ‖F x‖ ≤ K) (he : 0 ≤ ε) (hT : 0 ≤ T)
    (hp : ∀ y, 0 ≤ p y) (hc : ∀ y, window a x y * p y ≤ Real.exp d - 1)
    (h : ∀ y, ‖G y-F y‖ ≤ p y * envelope a b F y + ε*T + (b-b')) :
    envelope (2*a) b' G x ≤ Real.exp d * envelope a b F x + ε*T := by
  apply env_le
  intro y
  have hw := window_unit ha x y
  have hn := window_nn a x y
  have hg := (sub_le_iff_le_add.mp (norm_sub_norm_le (G y) (F y))).trans (add_le_add_right (h y) _)
  have hc' : window (2*a) x y * (p y * envelope a b F y) ≤
      (Real.exp d - 1) * envelope a b F x := by
    rw [window_dbl,mul_mul_mul_comm]
    exact mul_le_mul (hc y) (env_move ha hb hf _ _) (mul_nonneg hn (env_nn ha hb hf _))
      ((mul_nonneg hn (hp y)).trans (hc y))
  have hh : window (2*a) x y * ‖F y‖ + b ≤ envelope a b F x := by
    rw [window_dbl]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hn hw)
      (norm_nonneg _)) _).trans (env_ge ha hf _ _)
  have h₁ := mul_le_mul_of_nonneg_left hg (window_nn (2*a) x y)
  have h₂ := mul_le_of_le_one_left (mul_nonneg he hT) (window_unit (by positivity : 0 ≤ 2*a) x y)
  have h₃ := mul_le_of_le_one_left (sub_nonneg.mpr hb') (window_unit (by positivity : 0 ≤ 2*a) x y)
  linarith only [h₁,h₂,h₃,hc',hh]

end Critical.Shield.Spatial
