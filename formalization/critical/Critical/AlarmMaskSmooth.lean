import Critical.AlarmMaskGraph

/-! Uniform bounds for the distorted pullback, and its approximation
on fixed tests by the normalized inverse. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Medium
variable {s α δ : ℝ} {a : RealAxis.HeatSymbol} {b : Kinetic}
    (p : Medium a b s δ) {G : KineticMatrix}

def ceiling (α δ : ℝ) := (2*(1+α⁻¹)+1)/δ

theorem ceiling_nonneg (ha : 0 < α) (hd : 0 < δ) : 0 ≤ ceiling α δ := by
  unfold ceiling
  positivity

theorem test_uniform (hg : matrixCube G (1/8)) (hc : b.D = (matrixHeat G hg).D)
    (hd : 0 < δ) (ha : 0 < α) (hu : s ≤ 1) (u : UnitTorusL2) :
    ‖p.state (terminalSmoothing α s ha.le p.step.pos u)‖ ≤ ceiling α δ * ‖u‖ := by
  have hs := p.step.pos
  obtain ⟨y,hy,hb⟩ := HalfMask.smoothed ha hs hu u
  have he : ‖b.D y‖ ≤ 2*‖bareDomainOperator 1 y‖ := by
    rw [hc]
    have h := anisotropy hg hg (by norm_num) y
    linarith only [norm_sub_norm_le ((matrixHeat G hg).D y) (bareDomainOperator 1 y),
      h,norm_nonneg (bareDomainOperator 1 y)]
  have hy' : ‖(y:UnitTorusL2)‖ ≤ ‖u‖ := by
    rw [hy]
    exact ((terminalSmoothing α s ha.le hs).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (torusFourierMultiplier_norm_le _ _ _))
  have h₀ : ‖Screen.corr a s y‖ ≤ s⁻¹ * ‖u‖ :=
    ((Screen.corr a s).le_of_opNorm_le (TestingScale.corr_size a hs) _).trans
      (mul_le_mul_of_nonneg_left hy' (inv_pos.mpr hs).le)
  rw [← hy,p.solve,diagonal]
  refine (p.step.R.le_of_opNorm_le (p.R_norm hd) _).trans
    ((mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add he h₀))
      (div_pos hs hd).le).trans ?_)
  rw [ceiling,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hd,
    mul_add,← mul_assoc s _ ‖u‖,mul_inv_cancel₀ hs.ne']
  linarith only [hb]

theorem test_approx (hg : matrixCube G (1/8)) (hc : b.D = (matrixHeat G hg).D)
    (hd : 0 < δ) (ha : 0 ≤ α) (u : UnitTorusDomain) :
    ‖p.state (terminalSmoothing α s ha p.step.pos u) -
      p.step.R ((s⁻¹:ℝ) • (u:UnitTorusL2))‖ ≤ (4+α)/δ*(s*‖bareDomainOperator 1 u‖) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (p.step.R (Screen.corr a s u)) _).trans ?_
  rw [← map_sub]
  have hs := p.step.pos
  exact (add_le_add (p.intensity hg hc hd ha u)
    ((p.step.R.le_of_opNorm_le (p.R_norm hd) _).trans (mul_le_mul_of_nonneg_left
      (HalfMask.corr_error hs a u) (div_pos hs hd).le))).trans_eq (by ring)

end Medium

namespace Series
variable {x : Series v z} {a : TestingScale (windows v z)}

structure Aligned (x : Series v z) (d : ℕ) (a : TestingScale (windows v z)) : Prop where
  pos : 0 < a.α
  time : ∀ p : ℕ × ℕ, a.τ p = ((x.track p.2).level (d+p.1)).s

def inverseLift (x : Series v z) (d : ℕ) (p : ℕ × ℕ) : Beam :=
  let r := (x.track p.2).medium (d+p.1)
  (r.step.R.restrictScalars ℝ) ∘L
    (((x.track p.2).level (d+p.1)).s⁻¹ • (windows v z p.2).view.adjoint)

theorem inverseLift_bound (x : Series v z) (d : ℕ) (p : ℕ × ℕ) (f : EuclideanRealL2) :
    ‖x.inverseLift d p f‖ ≤ (10*q.setup.δ)⁻¹*‖f‖ := by
  let r := (x.track p.2).medium (d+p.1)
  let s := ((x.track p.2).level (d+p.1)).s
  have hs : 0 < s := r.step.pos
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  change ‖r.step.R ((s⁻¹:ℝ) • (windows v z p.2).view.adjoint f)‖ ≤ _
  refine (r.step.R.le_of_opNorm_le (r.R_norm hd) _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le),← mul_assoc]
  have he : s/(10*q.setup.δ)*s⁻¹ = (10*q.setup.δ)⁻¹ := by field_simp; ring
  rw [show ((x.track p.2).level (d+p.1)).s = s by rfl,he]
  exact mul_le_mul_of_nonneg_left ((windows v z p.2).lift_norm _) (inv_nonneg.mpr hd.le)

end Series
end Critical.Shield.Alarm
