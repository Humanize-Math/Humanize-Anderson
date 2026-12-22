import Critical.AnnulusPowerPlate
import Critical.AnnulusFreeGradientSingleRows


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance ordinaryPowerColumnsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Room
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {i k : ℕ} (h : s.Room w)
  {z : ℕ → Ω} {r b C : ℝ}
local notation "ν" => (volume : Measure UnitTorus)


open Spatial.Fourth Tangent.FreeSum
local notation "V" => UnitTorusL2
variable {κ t U T : ℝ} {a : Contact (ℕ → Ω) β} {ht : 0 < t} {z' : ℕ → Ω}

variable {x : UnitTorus} {u : V} {Z : ℝ}


open Shot

variable {θ : ℝ} {n : ℕ}


open Spatial.Quartic

theorem plain_weight16 (x : UnitTorus) (r : ℝ) (u : V) :
    weightedColumn 0 r x u = u := by
  apply Lp.ext
  filter_upwards [torusMultiplication_coe (radial 0 r x) u] with y hy
  rw [weightedColumn,hy]
  simp [Spatial.Fourth.radial]

theorem plain_probe16 {D : ℝ} (hr : 0 < r) (hd : D ≤ Z^8)
    (hu : Mass16 u (D*r^4)) : ScaledSixteenth u x 0 r (Z*r^4) := by
  unfold ScaledSixteenth
  rw [mul_zero,plain_weight16]
  have hs : ((Z*r^4)/r^3)^8/r^4 = Z^8*r^4 := by field_simp; ring
  rw [hs]
  exact hu.mono (mul_le_mul_of_nonneg_right hd (by positivity))

theorem unscale16 {D : ℝ} (hr : 0 < r) (hd : D ≤ Z^8)
    (hu : Mass16 (((r^2 : ℝ):ℂ) • u) (D*(r^2)^2)) :
    ScaledSixteenth u x 0 r Z := by
  let v : V := ((r^2 : ℝ):ℂ) • u
  have he : (fun y => ‖u y‖^16) =ᵐ[ν] fun y => ‖v y‖^16/(r^2)^16 := by
    filter_upwards [Lp.coeFn_smul ((r^2 : ℝ):ℂ) u] with y hy
    simp only [v,hy,Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg r),mul_pow]
    field_simp
  unfold ScaledSixteenth
  rw [mul_zero,plain_weight16]
  refine ⟨(hu.1.div_const _).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_div]
  refine (div_le_div_of_nonneg_right hu.2 (by positivity)).trans ?_
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hd (by positivity)) (by positivity)).trans_eq (by field_simp; ring)

def pulseCost16 := 1+16*exists_physicalHeatVector_norm_le_inverse.choose

theorem pulseCost16_pos : 0 < pulseCost16 :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (by norm_num) exists_physicalHeatVector_norm_le_inverse.choose_spec.1)

theorem power_column16 {D : ℝ} (hr : 0 < r) (he : a.S = r^2) (hr' : r ≤ 1)
    (hd : D ≤ Z^8) (ha : PowerArc16 a z D pulseCost16) :
    ScaledSixteenth (column a z (show 0 < a.S/16 by linarith only [a.positive]) x) x 0 r Z := by
  have h₀ : 0 < a.S/16 := by linarith only [a.positive]
  let f := physicalHeatVector (L:=1) h₀ x
  have hh : a.S ≤ 1 := by rw [he]; nlinarith
  have hf : ‖(a.S:ℂ) • f‖ ≤ pulseCost16 := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos a.positive]
    have hb := exists_physicalHeatVector_norm_le_inverse.choose_spec.2 h₀
      (by linarith only [hh]) x
    refine (mul_le_mul_of_nonneg_left hb a.positive.le).trans ?_
    unfold pulseCost16
    have := a.positive
    field_simp
    linarith
  have h₁ := ha _ hf
  rw [map_smul,he] at h₁
  exact unscale16 hr hd h₁

theorem Gather16.rows {D : ℝ} {hk : k ≤ s.grid.k} {hy : t ∈ s.grid.arc k}
    (ht : Real.exp t ≤ 1) (hd : D ≤ Z^8)
    (hp : h.Gather16 hk hy z D pulseCost16) :
    h.UnweightedRows (h.contact hk hy) k (Real.exp t) Z z := by
  refine ⟨?_,fun x => power_column16 (Real.exp_pos _) (h.true_arc_time hk hy) ht hd hp.2⟩
  intro j hj hj' x l
  exact plain_probe16 (Real.sqrt_pos.mpr (s.grid.pos _)) hd (hp.1 j hj' x l)

end Gauge.Room
end Critical.Shield.Method.Vary
