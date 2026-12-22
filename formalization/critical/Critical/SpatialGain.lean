import Critical.SpatialOptic

/-! Reconstruction uses a slower exponential weight at the larger
heat time. The resulting feedback term involves the supremum of
the weighted norms and is absorbed before passing to point values. -/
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
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}

variable {r δ ξ : ℝ}

theorem W_slow (hr : Small r) (hs : Small s) (h : s ≤ r)
    (hi : 0 < ξ) (he : 0 < η) (hd : 2*Real.pi*ξ ≤ 2*η/3)
    (x : UnitTorus) (u : UnitTorusL2) :
    W x s η u ≤ Real.exp ξ * W x r ξ u := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight (radial x s η)) u,
    torusMultiplication_coe (unitTorusExponentialWeight (radial x r ξ)) u] with y h₁ h₂
  rw [Decay.weight,Decay.weight,h₁,h₂,norm_mul,norm_mul]
  change ‖(Real.exp (radial x s η y):ℂ)‖ * ‖u y‖ ≤ _ *
    (‖(Real.exp (radial x r ξ y):ℂ)‖ * ‖u y‖)
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le,← mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have ha := (screeningDistanceWeight_bounds x y hs.pos hs.unit he.le).1
  have hb := (screeningDistanceWeight_bounds x y hr.pos hr.unit hi.le).2
  change -screeningDistanceWeight x s η y ≤ ξ + -screeningDistanceWeight x r ξ y
  have h₀ : ξ/r * (r+2*Real.pi*dist y x) ≤ ξ + η/s * (2*dist y x/3) := by
    have := hr.pos
    calc
      _ = ξ + (2*Real.pi*ξ) * (dist y x/r) := by field_simp; ring
      _ ≤ ξ + (2*η/3) * (dist y x/s) := add_le_add le_rfl
        (mul_le_mul hd (div_le_div_of_nonneg_left dist_nonneg hs.pos h)
         (by positivity) (by positivity))
      _ = _ := by ring
  linarith only [ha,hb,h₀]

theorem W_ceiling (hs : Small s) (hk : 0 ≤ κ) (x : UnitTorus) (u : UnitTorusL2) :
    W x s κ u ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight (radial x s κ)) u]
    with y hy
  rw [Decay.weight,hy,norm_mul]
  change ‖(Real.exp (radial x s κ y):ℂ)‖ * ‖u y‖ ≤ _
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_))
  have := hs.pos
  exact le_trans (by positivity) (screeningDistanceWeight_bounds x y hs.pos hs.unit hk).1

theorem absorb {Y : Type} [Nonempty Y] {U X : Y → ℝ}
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hd : δ ≤ 1/2) (hT : ∀ x, U x ≤ T)
    (hx : ∀ x, 0 ≤ X x) (hb : ∃ K : ℝ, ∀ x, X x ≤ K)
    (h : ∀ L ≥ 0, (∀ x, X x ≤ L) → ∀ x, X x ≤ C*U x + δ*L) :
    (∀ x, X x ≤ 2*C*T) ∧ (∀ x, X x ≤ C*U x + δ*(2*C*T)) := by
  let L := ⨆ x, X x
  obtain ⟨K,hK⟩ := hb
  have hl (x) : X x ≤ L := le_ciSup (f := X) (by
    refine ⟨K,?_⟩
    rintro _ ⟨x,rfl⟩
    exact hK x) x
  obtain ⟨x⟩ := (inferInstance : Nonempty Y)
  have hn := (hx x).trans (hl x)
  have hc : L ≤ C*T + (1/2)*L := ciSup_le fun y =>
    (h L hn hl y).trans (add_le_add (mul_le_mul_of_nonneg_left (hT y) hC)
      (mul_le_mul_of_nonneg_right hd hn))
  have ht : L ≤ 2*C*T := by linarith only [hc]
  exact ⟨fun y => (hl y).trans ht, fun y => (h L hn hl y).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht hδ))⟩

theorem W_gain (hs : Small s) (hk : 0 ≤ κ) (hC : 0 ≤ C)
    (hδ : 0 ≤ δ) (hd : δ ≤ 1/2) (U : UnitTorus → ℝ) (hT : ∀ x, U x ≤ T)
    (h : ∀ L ≥ 0, (∀ x, W x s κ u ≤ s^2*L) → ∀ x, W x s κ u ≤ s^2*(C*U x + δ*L)) :
    (∀ x, W x s κ u ≤ s^2*(2*C*T)) ∧
    (∀ x, W x s κ u ≤ s^2*(C*U x + δ*(2*C*T))) := by
  have hp := sq_pos_of_pos hs.pos
  obtain ⟨h₁,h₂⟩ := absorb (X := fun x => W x s κ u / s^2) hC hδ hd hT
    (fun x => div_nonneg (W_nn x s κ u) hp.le)
    ⟨‖u‖/s^2, fun x => div_le_div_of_nonneg_right (W_ceiling hs hk x u) hp.le⟩
    (fun L hL hl x => (div_le_iff₀' hp).mpr
      (h L hL (fun y => (div_le_iff₀' hp).mp (hl y)) x))
  exact ⟨fun x => (div_le_iff₀' hp).mp (h₁ x),fun x => (div_le_iff₀' hp).mp (h₂ x)⟩

end Critical.Shield.Spatial
