import Critical.OriginMaskLocal

/-! The slowly varying resolvent response in one insertion cell.
Both differences are taken after a local phase rotation. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
open Alarm Alarm.Mass Set

variable {σ κ : ℝ} {x : UnitTorus}

def capGreen (z : Z) (A : H →ₗ[ℂ] H) (σ : ℝ) : H →ₗ[ℂ] H :=
  (((σ^2)⁻¹:ℝ):ℂ) • A.comp (a.G z).toLinearMap

def planeLimit (z : Z) (A : H →ₗ[ℂ] H) (x : UnitTorus) (σ C : ℝ) :=
  ∀ {D : ℝ}, 0 ≤ D → ∀ {f : H}, LocalizedSource x σ D f →
    ‖A (a.G z f)‖ ≤ C*σ^4*D

variable {a} {z : Z} {A : H →ₗ[ℂ] H}

theorem planeLimit.centered (h : planeLimit a z A x σ C) (hs : 0 < σ)
    (hd : 0 ≤ D) {f : H} (hf : LocalizedSource x σ D f) :
    ‖capGreen a z A σ f‖ ≤ C*σ^2*D := by
  change ‖(((σ^2)⁻¹:ℝ):ℂ) • A (a.G z f)‖ ≤ _
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (h hd hf) (by positivity : 0 ≤ (σ^2)⁻¹)).trans_eq
    (by field_simp; ring)

theorem planeLimit.approx (h : planeLimit a z A x σ C) (hs : 0 < σ) (ht : a.S = σ^2)
    (hk : a.a.ω k ≤ 256) :
    ‖A (waveAt a z k : H) - capGreen a z A σ (e k)‖ ≤ 256*C*σ^4 := by
  have he : (waveAt a z k : H) = (((shortAt a k)⁻¹:ℝ):ℂ) • a.G z (e k) := by
    rw [Complex.ofReal_inv,green_plane,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr
      (short_pos a k).ne')]
  have hd : (shortAt a k)⁻¹ = a.a.ω k + correctionSymbol a.S (a.a.ω k) :=
    inv_eq_of_mul_eq_one_right (cutoffGreenSymbol_mul_regularized a.positive (a.a.pos k))
  have hl := inv_anti₀ (short_pos a k) (cutoffGreenSymbol_le_time (τ := a.S) (a.a.pos k))
  rw [ht] at hl
  have hh : (shortAt a k)⁻¹-(σ^2)⁻¹ ≤ 256 := by
    rw [hd,← ht]
    linarith only [hk,correctionSymbol_le_inv_time a.positive (a.a.pos k)]
  rw [he,map_smul]
  change ‖_ - (((σ^2)⁻¹:ℝ):ℂ) • A (a.G z (e k))‖ ≤ _
  rw [← sub_smul,← Complex.ofReal_sub,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr hl)]
  exact (mul_le_mul hh (h zero_le_one (plane_source hs k x))
    (norm_nonneg _) (by norm_num)).trans_eq (by ring)

structure Trio (u v w : H) (C σ : ℝ) : Prop where
  center : ‖u‖ ≤ C*σ^2
  up : ‖v-u‖ ≤ C*σ^3
  down : ‖w-u‖ ≤ C*σ^3
  both : ‖v-u+(w-u)‖ ≤ C*σ^4

theorem planeLimit.trio (h : planeLimit a z A x σ C)
    (hs : 0 < σ) (hu : σ ≤ 1) (ht : a.S = σ^2) (hc : 0 ≤ C)
    (hk : squareSum (periodicFrequency 1 k) ≤ 128)
    (hsym : ∀ i, squareSum (periodicFrequency 1 i) ≤ 128 → a.a.ω i ≤ 256) :
    Trio (A (waveAt a z 0 : H)) (turn k x • A (waveAt a z k : H))
      (turn (-k) x • A (waveAt a z (-k) : H)) (20000*C) σ := by
  let L := capGreen a z A σ
  let f (i : I) := A (waveAt a z i : H)
  let d (i : I) := f i - L (e i)
  have h₀ : squareSum (periodicFrequency 1 (0:I)) ≤ 128 := by
    norm_num [squareSum,periodicFrequency,gridPoint]
  have hD (i) (hi : squareSum (periodicFrequency 1 i) ≤ 128) :
      ‖d i‖ ≤ 256*C*σ^4 := h.approx hs ht (hsym i hi)
  have hn := negative_small k hk
  let g (i : I) := turn i x • d i - d 0
  have hg (i) (hi : squareSum (periodicFrequency 1 i) ≤ 128) :
      ‖g i‖ ≤ 512*C*σ^4 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,turn_norm,one_mul]
    linarith only [hD i hi,hD 0 h₀]
  have he (i : I) : turn i x • f i - f 0 = g i + L (dif i x) := by
    unfold g d dif
    rw [map_sub,map_smul,smul_sub]
    abel
  have h₃ : C*σ^3 ≤ C*σ^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.le hu (by decide)) hc
  have h₄ : C*σ^4 ≤ C*σ^3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.le hu (by decide)) hc
  have hP (i) (hi : squareSum (periodicFrequency 1 i) ≤ 128) :
      ‖turn i x • f i - f 0‖ ≤ 20000*C*σ^3 := by
    rw [he]
    refine (norm_add_le _ _).trans ?_
    have hf : ‖L (dif i x)‖ ≤ _ := h.centered hs (by positivity) (dif_source hs hi x)
    linarith only [hf,hg i hi,h₄,norm_nonneg (g i)]
  refine ⟨?_,hP k hk,hP _ hn,?_⟩
  · have hf : ‖L (e 0)‖ ≤ _ := h.centered hs zero_le_one (plane_source hs 0 x)
    change ‖f 0‖ ≤ _
    rw [show f 0 = d 0 + L (e 0) from (sub_add_cancel _ _).symm]
    refine (norm_add_le _ _).trans ?_
    linarith only [hf,hD 0 h₀,h₃,h₄,norm_nonneg (d 0)]
  change ‖turn k x • f k - f 0 + (turn (-k) x • f (-k) - f 0)‖ ≤ _
  rw [he,he,add_add_add_comm,← map_add]
  have hf : ‖L (dif k x + dif (-k) x)‖ ≤ _ :=
    h.centered hs (by positivity) (dif_pair hs hk x)
  exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) hf).trans
    (by linarith only [hg k hk,hg (-k) hn,norm_nonneg (g k)]))

end Critical.Shield.Method.Vary.Gauge.Shot
